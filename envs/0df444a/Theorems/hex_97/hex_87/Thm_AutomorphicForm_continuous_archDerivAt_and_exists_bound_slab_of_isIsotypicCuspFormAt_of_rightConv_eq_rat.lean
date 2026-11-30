-- Prove2me | Theorems.hex_97.hex_87.Thm_AutomorphicForm_continuous_archDerivAt_and_exists_bound_slab_of_isIsotypicCuspFormAt_of_rightConv_eq_rat
-- name    : AutomorphicForm.continuous_archDerivAt_and_exists_bound_slab_of_isIsotypicCuspFormAt_of_rightConv_eq_rat
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:28:53.363847+00:00
-- url     : https://prove2.me/theorems/9787bac5-2a6d-55e9-9dbd-0b6da3fda24e
-- title:
--   Smoothness and slab bounds for archimedean derivatives of cusp forms
-- statement:
--   Fix over $\mathbb{Q}$ the carrier data `productionPinsGeneral ℚ`, a homomorphism $\xi$ from its central subgroup $(\mathrm{productionPinsGeneral}\ \mathbb{Q}).Z$ to $\mathbb{C}^\times$, an ideal $N$ of $\mathcal{O}_{\mathbb{Q}}$, a finite set $S$ of height-one primes of $\mathcal{O}_{\mathbb{Q}}$, a Hecke eigensystem $\Theta$ over $\mathbb{Q}$ with complex coefficients (a level ideal, nonzero, together with families $a_v, b_v$), and a function $\varphi$ on $\mathrm{GL}_2$ of the adeles of $\mathbb{Q}$ with values in $\mathbb{C}$. Assume `IsIsotypicCuspFormAt`, i.e. $\varphi$ is a smooth cuspidal automorphic function at these pins with central character $\xi$, is continuous, is invariant under right translation by the level group $(\mathrm{productionPinsGeneral}\ \mathbb{Q}).U\,N$, is a Hecke-coset eigenfunction with eigenvalue $\Theta.a\,v$ at each $v \notin S$, and satisfies $\varphi(\mathrm{diag}(\det(\mathrm{gen}\,v))\,g) = b_v\,\varphi(g)$ for $v \notin S$. Assume further that $\varphi$ is reproduced by right convolution against some factorizable test function $\alpha$ (a product of an archimedean and a finite test factor), i.e. $\mathrm{rightConv}\ \mathbb{Q}\ \varphi\ \alpha = \varphi$, and let $0 < e_1 < e_2$ be reals. Write $w$ for the default infinite place of $\mathbb{Q}$, real by total reality. The conclusion has four parts: $\varphi$ is archimedean-smooth at $w$, that is, for every $g$ the map $e \mapsto \varphi(g \cdot \mathrm{archRealLiftAt}\ e)$ is $C^\infty$ on the set of $2 \times 2$ real matrices of nonzero determinant; for each of the three flow directions $d \in \{H, E, F^-\}$ the derivative $\mathrm{archDerivAt}$, $g \mapsto \frac{d}{dt}\varphi(g\cdot \mathrm{archFlowAt}\ d\ t)|_{t=0}$, is continuous; all nine second derivatives $\mathrm{archDerivAt}\ d\ (\mathrm{archDerivAt}\ d'\ \varphi)$ are continuous; and there is a single real $B$ bounding $\|\varphi(g)\|$, all $\|\mathrm{archDerivAt}\ d\ \varphi(g)\|$ and all $\|\mathrm{archDerivAt}\ d\ (\mathrm{archDerivAt}\ d'\ \varphi)(g)\|$ on the determinant slab of those $g$ with $\mathrm{ideleNorm}(\det g) \in [e_1, e_2]$.
--
--   This packages the regularity and Siegel-slab growth input needed for the archimedean analysis of an isotypic cuspidal Hecke eigenfunction on $\mathrm{GL}_2$ over $\mathbb{Q}$: smoothing by a factorizable test function makes the three one-parameter flow derivatives at the real place available as continuous functions with a uniform bound on each determinant slab. It is used in the Langlands–Tunnell part of the development, in the proof that the archimedean Casimir eigenvalue of such a form is real.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_AutomorphicForm_continuous_archDerivAt_and_exists_bound_slab_of_isIsotypicCuspFormAt_of_rightConv_eq_rat.lean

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
open LanglandsTunnell LanglandsTunnell.RankinSelberg RSCarrier UnramifiedWhittaker AutomorphicForm.CuspidalConstituent

open RealArchParam in

theorem AutomorphicForm.continuous_archDerivAt_and_exists_bound_slab_of_isIsotypicCuspFormAt_of_rightConv_eq_rat
    (ξ : (productionPinsGeneral ℚ).Z →* ℂˣ) (N : Ideal (𝓞 ℚ)) (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (Θ : HeckeEigensystem ℚ ℂ)
    (φ : AdelicGL2 (𝓞 ℚ) ℚ → ℂ) (hφ : IsIsotypicCuspFormAt ℚ (productionPinsGeneral ℚ) ξ N S Θ φ)
    (hconv : ∃ α : AdelicGL2 (𝓞 ℚ) ℚ → ℂ, IsFactorizableTestFn ℚ α ∧ rightConv ℚ φ α = φ)
    (e₁ e₂ : ℝ) (he₁ : 0 < e₁) (he : e₁ < e₂) :
    IsArchSmoothAt (IsTotallyReal.isReal (default : InfinitePlace ℚ)) φ ∧
    (∀ d : ArchDir, Continuous (archDerivAt (IsTotallyReal.isReal (default : InfinitePlace ℚ)) d φ)) ∧
    (∀ d d' : ArchDir, Continuous (archDerivAt (IsTotallyReal.isReal (default : InfinitePlace ℚ)) d (archDerivAt (IsTotallyReal.isReal (default : InfinitePlace ℚ)) d' φ))) ∧
    ∃ B : ℝ, ∀ g : AdelicGL2 (𝓞 ℚ) ℚ, TateGlobal.ideleNorm ℚ (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc e₁ e₂ →
      ‖φ g‖ ≤ B ∧ (∀ d : ArchDir, ‖archDerivAt (IsTotallyReal.isReal (default : InfinitePlace ℚ)) d φ g‖ ≤ B) ∧
        (∀ d d' : ArchDir, ‖archDerivAt (IsTotallyReal.isReal (default : InfinitePlace ℚ)) d (archDerivAt (IsTotallyReal.isReal (default : InfinitePlace ℚ)) d' φ) g‖ ≤ B) := by sorry
