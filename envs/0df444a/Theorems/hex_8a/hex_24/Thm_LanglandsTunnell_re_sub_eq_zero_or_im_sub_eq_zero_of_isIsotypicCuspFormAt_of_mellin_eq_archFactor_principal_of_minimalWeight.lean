-- Prove2me | Theorems.hex_8a.hex_24.Thm_LanglandsTunnell_re_sub_eq_zero_or_im_sub_eq_zero_of_isIsotypicCuspFormAt_of_mellin_eq_archFactor_principal_of_minimalWeight
-- name    : LanglandsTunnell.re_sub_eq_zero_or_im_sub_eq_zero_of_isIsotypicCuspFormAt_of_mellin_eq_archFactor_principal_of_minimalWeight
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:30:11.015121+00:00
-- url     : https://prove2.me/theorems/8a24409f-1986-549e-b2dd-903dcfd8641c
-- title:
--   Unitarity of the archimedean principal-series parameter over ℚ
-- statement:
--   Fix a character $\xi$ of the central subgroup $Z$ of the idele units attached to the production pins `productionPinsGeneral ℚ`, a nonzero ideal $N$ of $\mathcal O_{\mathbb Q}$, a finite set $S$ of finite places, and a Hecke eigensystem $\Theta$ over $\mathbb Q$ with complex coefficients. Let $\varphi : \mathrm{GL}_2(\mathbb A_{\mathbb Q}) \to \mathbb C$ satisfy `IsIsotypicCuspFormAt`, i.e. $\varphi$ is a smooth cuspidal automorphic function for these pins with central character $\xi$, is continuous, is right invariant under the level subgroup $U(N)$, is a Hecke coset eigenfunction with eigenvalue $\Theta.a\,v$ at every $v \notin S$, and satisfies the central relation with eigenvalue $(\Theta.\mathrm{toRawCentral}).b\,v$ at those $v$; assume $\varphi \neq 0$ and that $\varphi$ is reproduced by right convolution against some factorizable test function (archimedean factor smooth of compact support, finite factor locally constant of compact support). Assume an integer $k_0$ with `HasArchCharacterAt₀` for $\varphi$ at the infinite place of $\mathbb Q$ with respect to `archWeightCharAt`, the $k_0$-th power of the weight-one character of the rotation subgroup. Assume functions $WA$ on $\mathrm{GL}_2(\mathbb R)$, $Wf$ on the finite adelic subgroup and $Wr$ on $\mathbb R$ such that the $\psi_{\mathbb Q}$-Whittaker coefficient of $\varphi$ at $\alpha = 1$ factorises at every $g$ as $WA(\mathrm{ratArchGL2}\,g)\cdot Wf(\mathrm{finFactor}\,g)$, that $WA(\mathrm{diag}(t,1)) = Wr(t)$ for every $t \in \mathbb R^\times$, and that this Whittaker coefficient is not identically zero. Finally, let $u_1,u_2 \in \mathbb C$ and $a_1,a_2,\mathrm{par}_0 \in \mathbb Z/2$, and assume: the archimedean local component of $\xi$ (transported along $\mathrm{Subgroup.topEquiv}^{-1}$) at the place of $\mathbb Q$ is $x \mapsto \|x\|^{\mathrm{mult}\cdot(u_1+u_2+1)}(x/\|x\|)^{(a_1+a_2).\mathrm{val}}$; that $(k_0 : \mathbb C) = \mathrm{signShift}(a_1+\mathrm{par}_0) + \mathrm{signShift}(a_2+\mathrm{par}_0)$; that $\mathrm{par}_0 = a_1$; and that for each $b \in \mathbb Z/2$ equal to $\mathrm{par}_0$ or to $\mathrm{par}_0 + a_1 + a_2$ there is $s_0 \in \mathbb R$ such that for $\operatorname{Re} s > s_0$ the Mellin transform of $t \mapsto (Wr(t) + (-1)^{b}Wr(-t))/t$ converges and equals the archimedean factor of the principal parameter $(u_1, a_1+b, u_2, a_2+b)$, namely $\Gamma_{\mathbb R}(s + u_1 + \mathrm{signShift}(a_1+b))\,\Gamma_{\mathbb R}(s + u_2 + \mathrm{signShift}(a_2+b))$. The conclusion is that $\operatorname{Re}(u_1-u_2) = 0$, or else $\operatorname{Im}(u_1-u_2) = 0$ and $a_1 = a_2$.
--
--   This is the unitarity (Bargmann-type) constraint on the archimedean component of a cuspidal automorphic form on $\mathrm{GL}_2/\mathbb Q$, expressed through the principal-series parameter $(u_1,a_1,u_2,a_2)$ read off from the Mellin transforms of the even and odd symmetrisations of the torus Whittaker function: the parameter is either tempered-type (purely imaginary difference) or of complementary-series type with matching signs. It feeds the construction of a unitary shaped Whittaker vector with prescribed torus profile for an arithmetically genuine cuspidal realisation over $\mathbb Q$.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_LanglandsTunnell_re_sub_eq_zero_or_im_sub_eq_zero_of_isIsotypicCuspFormAt_of_mellin_eq_archFactor_principal_of_minimalWeight.lean

import Definitions.hex_d0.hex_08.Def_AutomorphicForm_ProductionPinsGeneral
import Definitions.hex_60.hex_70.Def_LanglandsTunnell_RankinSelbergEuler
import Definitions.hex_40.hex_4d.Def_LanglandsTunnell_RS22GlobalIntegral
import Definitions.hex_45.hex_4e.Def_AutomorphicForm_GodementSection
import Definitions.hex_33.hex_c0.Def_LanglandsTunnell_RSCarrier
import Definitions.hex_9c.hex_94.Def_LanglandsTunnell_RSCarrierSplit
import Definitions.hex_4a.hex_e1.Def_LanglandsTunnell_DeltaLift
import Definitions.hex_51.hex_ba.Def_AutomorphicForm_WhittakerCoefficient
import Definitions.hex_38.hex_ba.Def_AutomorphicForm_SiegelCoordinates
import Definitions.hex_d6.hex_f3.Def_AutomorphicForm_RowIsometryInvariance
import Definitions.hex_26.hex_12.Def_NumberField_StandardGlobalAddCharRat
import Definitions.hex_13.hex_aa.Def_UnramifiedWhittaker_HeckeRecursion
import Definitions.hex_1c.hex_9c.Def_AdelicDock_LocalEmbedding
import Definitions.hex_95.hex_c5.Def_AutomorphicForm_LocalOrbitalBase
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.MellinTransform
import Definitions.hex_56.hex_47.Def_LanglandsTunnell_ArchParam
import Definitions.hex_2b.hex_1d.Def_AutomorphicForm_IsotypicCuspSpace
import Definitions.hex_6a.hex_b1.Def_AutomorphicForm_CuspidalConstituent
import Definitions.hex_ce.hex_74.Def_AutomorphicForm_RightConvolution
import Definitions.hex_00.hex_83.Def_AutomorphicForm_FactorizableTestFn
import Definitions.hex_e3.hex_d4.Def_LanglandsTunnell_ConverseData
import Definitions.hex_6e.hex_f0.Def_AutomorphicForm_ArchWeightCharTransport

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

open MeasureTheory NumberField NumberField.AdelicHaar NumberField.AdelicLevel NumberField.AdelicBox NumberField.AdelicFourier IsDedekindDomain
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering AutomorphicForm.SiegelCoordinates
open LanglandsTunnell LanglandsTunnell.RankinSelberg RSCarrier UnramifiedWhittaker
open AutomorphicForm.CuspidalConstituent

open RealArchParam in

theorem LanglandsTunnell.re_sub_eq_zero_or_im_sub_eq_zero_of_isIsotypicCuspFormAt_of_mellin_eq_archFactor_principal_of_minimalWeight
    (ξ : (productionPinsGeneral ℚ).Z →* ℂˣ) (N : Ideal (𝓞 ℚ)) (hN : N ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (Θ : HeckeEigensystem ℚ ℂ)
    (φ : AdelicGL2 (𝓞 ℚ) ℚ → ℂ) (hφ : IsIsotypicCuspFormAt ℚ (productionPinsGeneral ℚ) ξ N S Θ φ)
    (hne0 : φ ≠ 0) (hconv : ∃ α : AdelicGL2 (𝓞 ℚ) ℚ → ℂ, IsFactorizableTestFn ℚ α ∧ rightConv ℚ φ α = φ)
    (k₀ : ℤ) (hk : HasArchCharacterAt₀ ℚ (default : InfinitePlace ℚ)
      (archWeightCharAt (IsTotallyReal.isReal (default : InfinitePlace ℚ)) k₀) φ)
    (WA : GL (Fin 2) ℝ → ℂ) (Wf : finiteAdelicGL2Subgroup ℚ → ℂ) (Wr : ℝ → ℂ)
    (hW : ∀ g : AdelicGL2 (𝓞 ℚ) ℚ,
      whittakerCoefficient ℚ (productionPinsGeneral ℚ) NumberField.StandardAddChar.psiQ φ 1 g = WA (ratArchGL2 g) * Wf (finFactor g))
    (hdiag : ∀ t : ℝˣ, WA (diagOne t) = Wr (t : ℝ))
    (hne : ∃ g : AdelicGL2 (𝓞 ℚ) ℚ,
      whittakerCoefficient ℚ (productionPinsGeneral ℚ) NumberField.StandardAddChar.psiQ φ 1 g ≠ 0)
    (u₁ u₂ : ℂ) (a₁ a₂ : ZMod 2) (par₀ : ZMod 2)
    (hcen : LanglandsTunnell.Converse.IsArchCompAt ℚ (ξ.comp Subgroup.topEquiv.symm.toMonoidHom) (default : InfinitePlace ℚ)
      ((RealArchParam.principal u₁ a₁ u₂ a₂).centralExponent + 1)
      (((RealArchParam.principal u₁ a₁ u₂ a₂).centralSign.val : ℕ) : ℤ))
    (hk₀ : (k₀ : ℂ) = signShift (a₁ + par₀) + signShift (a₂ + par₀)) (hpar : par₀ = a₁)
    (hMel : ∀ b : ZMod 2, (b = par₀ ∨ b = par₀ + (RealArchParam.principal u₁ a₁ u₂ a₂).centralSign) →
      ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re →
        MellinConvergent (fun t : ℝ => (Wr t + (-1 : ℂ) ^ b.val * Wr (-t)) / (t : ℂ)) s ∧
          mellin (fun t : ℝ => (Wr t + (-1 : ℂ) ^ b.val * Wr (-t)) / (t : ℂ)) s =
            ((RealArchParam.principal u₁ a₁ u₂ a₂).twist 0 b).archFactor s) :
    (u₁ - u₂).re = 0 ∨ ((u₁ - u₂).im = 0 ∧ a₁ = a₂) := by sorry
