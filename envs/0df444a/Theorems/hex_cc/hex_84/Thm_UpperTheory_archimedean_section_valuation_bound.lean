-- Prove2me | Theorems.hex_cc.hex_84.Thm_UpperTheory_archimedean_section_valuation_bound
-- name    : UpperTheory.archimedean_section_valuation_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:39.275267+00:00
-- url     : https://prove2.me/theorems/cc846158-e9fa-5513-ba8d-f8de387a126b
-- title:
--   Upper Theory: archimedean section valuation bound
-- statement:
--   The Upper Theory construction uses the archimedean section valuation bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ArchimedeanSectionValuationBound.lean#L21-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ArchimedeanSectionValuationBound.lean#L21-L98

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_21.hex_88.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentVectorsReductionPrime
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_d6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCompleteDVRCompletionIntegralIffStatement
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_9c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfNormConst
import Definitions.hex_6c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostIntegerCharacterCompConjEqConjEmbedding
import Definitions.hex_23.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRamificationCompleteDVRValuationEqMulStatement
import Definitions.hex_c5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLineWeightCharacterTriangularFrameChangeStatement
import Definitions.hex_11.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemRangeOfValVLeOne
import Definitions.hex_b0.hex_e7.Def_Development_AutomorphicArithmetic_DivisorFrames_ArchimedeanSectionValuationBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.FlatDegreeCompare

theorem UpperTheory.archimedean_section_valuation_bound :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ), Laws U x → ∀ (Z : Comp Xo c) (τ : Psi H) (s : ArchSec U x Z (flatWt Dw τ)) (ρ : HeightOneSpectrum (𝓞 c.F) → ℝ), (∀ la, ∀ w ∈ valOn Z la, w s.sig = (ρ la : EReal)) → ∀ (K : Type) [Field K] [NumberField K] [Algebra c.F K] (y : FrPt Xo c K), LiesOn Z y → ∀ (t₀ : SAB H (Sp K)) (m1 : SABMap t₀ Xo.univ.t y.x) (v : Fin (Dw.mult τ.1) → (epsR K ⟶ t₀.G)) (v' : Fin (Dw.mult (conjEmb τ.1)) → (epsR K ⟶ t₀.G)), (∀ i, (v i).left ≫ m1.φ = y.u τ.1 i) → (∀ i, (v' i).left ≫ m1.φ = y.u (conjEmb τ.1) i) → Indep v → Indep v' → ∀ (π : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 c.F)) (ε : HeightOneSpectrum (𝓞 K) → ℕ), (∀ 𝔓 (z : c.F), 𝔓.valuation K (algebraMap c.F K z) = (π 𝔓).valuation c.F z ^ ε 𝔓) → ∀ (𝔓 : HeightOneSpectrum (𝓞 K)), HasModel t₀ 𝔓 → ∀ (a a' : ℝ), EigenvectorLieDegree.IsLocOrd t₀.G v 𝔓 a → EigenvectorLieDegree.IsLocOrd t₀.G v' 𝔓 a' → (ε 𝔓 : ℝ) * ρ (π 𝔓) = (vAdd 𝔓 (evR Xo c s.sig y) : ℝ) + (a - a') := by sorry
