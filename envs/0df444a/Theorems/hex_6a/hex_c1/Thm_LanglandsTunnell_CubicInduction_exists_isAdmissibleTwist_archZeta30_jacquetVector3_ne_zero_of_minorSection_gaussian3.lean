-- Prove2me | Theorems.hex_6a.hex_c1.Thm_LanglandsTunnell_CubicInduction_exists_isAdmissibleTwist_archZeta30_jacquetVector3_ne_zero_of_minorSection_gaussian3
-- name    : LanglandsTunnell.CubicInduction.exists_isAdmissibleTwist_archZeta30_jacquetVector3_ne_zero_of_minorSection_gaussian3
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:30:04.547556+00:00
-- url     : https://prove2.me/theorems/6ac13697-af27-5bcf-af63-48e0726ab32f
-- title:
--   Non-vanishing of the weight-zero minor-section archimedean zeta integral
-- statement:
--   Let $K$ be a number field with $[K:\mathbb{Q}]=3$ and let $\mu$ be an admissible twist of $K$, i.e. a continuous homomorphism $(\mathbb{A}_K)^\times\to\mathbb{C}^\times$ trivial on $K^\times$ and of absolute value $1$. Suppose data $u_{\mathbb{R}}(w),a_{\mathbb{R}}(w)\in\mathbb{C}\times\mathbb{Z}/2$ at the real places and $u_{\mathbb{C}}(w),k_{\mathbb{C}}(w)\in\mathbb{C}\times\mathbb{Z}$ at the complex places describe the archimedean local components of $\mu$ through `IsArchCompAt`, and that $\omega$ is a character of $(\mathbb{A}_\mathbb{Q})^\times$ whose component at the real place has exponent $\sum_w u_{\mathbb{R}}(w)+\sum_w 2u_{\mathbb{C}}(w)$ and twist $\sum_w a_{\mathbb{R}}(w)+\sum_w (k_{\mathbb{C}}(w)+1)$. Let $E$ be a homomorphism from the infinite ideles of $\mathbb{Q}$ to the ideles splitting the infinite part and with trivial finite part, $a\in\mathbb{Q}^\times$ with an infinite idele $a_\infty$ above it, $\psi_\infty=\psi_{\mathrm{arch}}(a\,\cdot)$, $\nu_{\mathrm{add}}$ the scaled transported Lebesgue measure as prescribed, and $\nu_{\mathrm{mul}}$ a Haar measure on the infinite ideles units (the conclusion involves $\nu_{\mathrm{mul}}$ only). Let $w_0$ be a real place and let $P_2$ be the archimedean parameter of the remaining places, either principal from the two other real places, or, when only one complex place $w_C$ remains, discrete of weight $|k_{\mathbb{C}}(w_C)|$ if $k_{\mathbb{C}}(w_C)\neq 0$ and $\mathrm{principal}(u_{\mathbb{C}},0,u_{\mathbb{C}},1)$ otherwise. Let $D$ be an `ArchDatumR` for $P_2$ whose Whittaker function transforms under `rowIsometrySubgroup₀ ℝ` by `archWeightCharℝ k₀`, is a Casimir eigenfunction with eigenvalue $P_2$'s Laplace eigenvalue, and is not identically zero, with $k_0$ minimal in the stated sense ($k_0\in\{0,1\}$ and $k_0\equiv a_1+a_2$ in the principal case, $k_0=m+1$ in the discrete case), and assume $k_0=0$ and that $a_{\mathbb{R}}(w_0)\neq a_1$ whenever $P_2=\mathrm{principal}(u_1,a_1,u_2,a_2)$. Let $S$ be the minor Schwartz section $S(M)=\bigl((M_{00}-iM_{01})M_{12}-(M_{10}-iM_{11})M_{02}\bigr)\,\mathrm{gaussian3}(M)$ on $2\times 3$ real matrices. Then there exist an admissible twist $\sigma$ of $\mathbb{Q}$ and $s\in\mathbb{C}$ such that the $GL_3\times GL_1$ archimedean zeta integral `archZeta30` of the Jacquet vector $\mathrm{jacquetVector3}\,D\,(u_{\mathbb{R}}(w_0))\,(a_{\mathbb{R}}(w_0))\,a\,\psi_\infty\,S$ against $\sigma\circ E$, taken at $s$ and at the identity, is non-zero.
--
--   This is the archimedean non-vanishing input for the minor Schwartz section in the cubic-induction Rankin–Selberg construction: the weight-zero case, in which the remaining archimedean parameter is principal with a common sign differing from the sign at $w_0$. It is used in the unfolding step that matches the archimedean zeta integral of the induced $GL_3$ Whittaker vector with the expected gamma factor.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_LanglandsTunnell_CubicInduction_exists_isAdmissibleTwist_archZeta30_jacquetVector3_ne_zero_of_minorSection_gaussian3.lean

import Definitions.hex_29.hex_b7.Def_LanglandsTunnell_CubicInduction_MirabolicMajorant
import Definitions.hex_d8.hex_95.Def_LanglandsTunnell_CubicLambda
import Definitions.hex_7a.hex_44.Def_LanglandsTunnell_CubicInduction_ArchZeta31
import Definitions.hex_94.hex_dc.Def_LanglandsTunnell_HeckeTate
import Definitions.hex_2a.hex_4f.Def_M4aHerbrand_SIdeleClassGroup
import Definitions.hex_ef.hex_5e.Def_RatIdele_Normalizer
import Definitions.hex_eb.hex_4f.Def_LanglandsTunnell_ArchBaseChange
import Definitions.hex_9c.hex_94.Def_LanglandsTunnell_RSCarrierSplit
import Definitions.hex_33.hex_c0.Def_LanglandsTunnell_RSCarrier
import Definitions.hex_de.hex_1a.Def_LanglandsTunnell_CubicInduction_ArchCentre3
import Definitions.hex_46.hex_14.Def_LanglandsTunnell_CubicInduction_JacquetVector3
import Definitions.hex_23.hex_8f.Def_LanglandsTunnell_ArchCasimirCompanion
import Definitions.hex_f3.hex_bd.Def_AutomorphicForm_ArchWeightChar

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open IsDedekindDomain NumberField AutomorphicForm LanglandsTunnell LanglandsTunnell.Converse
open NumberField.TateGlobal NumberField.AdelicLevel NumberField.AdelicBox NumberField.InfinitePlace.Completion
open LanglandsTunnell.RankinSelberg LanglandsTunnell.CubicInduction LanglandsTunnell.CubicLambda MeasureTheory
open scoped nonZeroDivisors
attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

open scoped Classical in

theorem LanglandsTunnell.CubicInduction.exists_isAdmissibleTwist_archZeta30_jacquetVector3_ne_zero_of_minorSection_gaussian3
    (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3)
    (μ : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) (hμ : IsAdmissibleTwist K μ)
    (uR : ∀ w : InfinitePlace K, w.IsReal → ℂ) (aR : ∀ w : InfinitePlace K, w.IsReal → ZMod 2)
    (uC : ∀ w : InfinitePlace K, w.IsComplex → ℂ) (kC : ∀ w : InfinitePlace K, w.IsComplex → ℤ)
    (huR : ∀ w, ∀ hw : w.IsReal, IsArchCompAt K μ w (uR w hw) ((aR w hw).val : ℤ))
    (huC : ∀ w, ∀ hw : w.IsComplex, IsArchCompAt K μ w (uC w hw) (kC w hw))
    (ω : (AdeleRing (𝓞 ℚ) ℚ)ˣ →* ℂˣ)
    (hω : ∀ v : InfinitePlace ℚ, v.IsReal →
      IsArchCompAt ℚ ω v
        ((∑ᶠ (w) (hw : w.IsReal), uR w hw) + (∑ᶠ (w) (hw : w.IsComplex), 2 * uC w hw))
        ((∑ᶠ (w) (hw : w.IsReal), ((aR w hw).val : ℤ)) + (∑ᶠ (w) (hw : w.IsComplex), (kC w hw + 1))))
    (E : (InfiniteAdeleRing ℚ)ˣ →* (AdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hE : ∀ u : (InfiniteAdeleRing ℚ)ˣ,
      M4aHerbrand.infPart (E u) = u ∧ RatIdele.finPart (E u) = 1)
    (a : ℚ) (aInf : (InfiniteAdeleRing ℚ)ˣ)
    (haInf : (aInf : InfiniteAdeleRing ℚ) = algebraMap ℚ (InfiniteAdeleRing ℚ) a)
    (psiInf : AddChar (InfiniteAdeleRing ℚ) ℂ)
    (hpsiInf : ∀ x : InfiniteAdeleRing ℚ,
      psiInf x = NumberField.StandardAddChar.psiArch (algebraMap ℚ (InfiniteAdeleRing ℚ) a * x))
    [mA : MeasurableSpace (InfiniteAdeleRing ℚ)] [BorelSpace (InfiniteAdeleRing ℚ)]
    [mT : MeasurableSpace (InfiniteAdeleRing ℚ)ˣ] [BorelSpace (InfiniteAdeleRing ℚ)ˣ]
    (ν_add : MeasureTheory.Measure (InfiniteAdeleRing ℚ))
    (hν_add : ν_add = ENNReal.ofReal (|(a : ℝ)| ^ ((1 : ℝ) / 2)) •
      MeasureTheory.Measure.map (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm MeasureTheory.volume)
    (ν_mul : MeasureTheory.Measure (InfiniteAdeleRing ℚ)ˣ) [ν_mul.IsHaarMeasure]
    (ha : a ≠ 0)
    (w₀ : InfinitePlace K) (h₀ : w₀.IsReal)
    (P₂ : RealArchParam)
    (hP₂ : ((∃ (w₁ w₂ : InfinitePlace K) (h₁ : w₁.IsReal) (h₂ : w₂.IsReal),
          w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₁ ≠ w₂ ∧ (∀ w : InfinitePlace K, w = w₀ ∨ w = w₁ ∨ w = w₂) ∧
          P₂ = RealArchParam.principal (uR w₁ h₁) (aR w₁ h₁) (uR w₂ h₂) (aR w₂ h₂)) ∨
        (∃ (wC : InfinitePlace K) (hC : wC.IsComplex), (∀ w : InfinitePlace K, w = wC ∨ w = w₀) ∧
          ((∃ hk : kC wC hC ≠ 0, P₂ = RealArchParam.discrete (uC wC hC) (kC wC hC).natAbs (Int.natAbs_pos.mpr hk)) ∨
           (kC wC hC = 0 ∧ P₂ = RealArchParam.principal (uC wC hC) 0 (uC wC hC) 1)))))
    (D : ArchDatumR P₂) (k₀ : ℤ)
    (hDW : ∀ (r : rowIsometrySubgroup₀ ℝ) (x : GL (Fin 2) ℝ),
        D.W ((x * (r : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          (archWeightCharℝ k₀ r : ℂ) * D.W (x : Matrix (Fin 2) (Fin 2) ℝ))
    (hDE : LanglandsTunnell.Converse.ArchCasimir.IsCasimirEigen D)
    (hDnz : ∃ g : GL (Fin 2) ℝ, D.W (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0)
    (hk₀min : (∀ (u₁ u₂ : ℂ) (a₁ a₂ : ZMod 2), P₂ = RealArchParam.principal u₁ a₁ u₂ a₂ →
        (k₀ = 0 ∨ k₀ = 1) ∧ ((k₀ : ZMod 2) = a₁ + a₂)) ∧
      (∀ (u : ℂ) (m : ℕ) (hm : 1 ≤ m), P₂ = RealArchParam.discrete u m hm → k₀ = (m : ℤ) + 1))
    (hk₀ : k₀ = 0)
    (hodd : ∀ (u₁ u₂ : ℂ) (a₁ a₂ : ZMod 2), P₂ = RealArchParam.principal u₁ a₁ u₂ a₂ → aR w₀ h₀ ≠ a₁)
    (S : Matrix (Fin 2) (Fin 3) ℝ → ℂ)
    (hS : S = fun M => ((((M 0 0 : ℝ) : ℂ) - Complex.I * ((M 0 1 : ℝ) : ℂ)) * ((M 1 2 : ℝ) : ℂ) -
        (((M 1 0 : ℝ) : ℂ) - Complex.I * ((M 1 1 : ℝ) : ℂ)) * ((M 0 2 : ℝ) : ℂ)) * gaussian3 M) :
    ∃ σ : (AdeleRing (𝓞 ℚ) ℚ)ˣ →* ℂˣ, IsAdmissibleTwist ℚ σ ∧
      ∃ s : ℂ, archZeta30 ν_mul (jacquetVector3 D (uR w₀ h₀) (aR w₀ h₀) (a : ℝ) psiInf S) (σ.comp E) s 1 ≠ 0 := by sorry
