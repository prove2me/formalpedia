-- Prove2me | Theorems.hex_c5.hex_2d.Thm_GlobalTheory_IsomLift_exists_isomMod
-- name    : GlobalTheory.IsomLift.exists_isomMod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:58:04.90161+00:00
-- url     : https://prove2.me/theorems/c52d3662-2f12-5c2d-91ac-5076db73e29f
-- title:
--   Isom Lift: exists isom Mod
-- statement:
--   The Isom Lift construction uses the exists isom Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsLiftHermitianIsometryModLevelSelfDual.lean#L155-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsLiftHermitianIsometryModLevelSelfDual.lean#L155-L209

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLattice
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTautologicalMarking
import Definitions.hex_78.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftHermitianIsometryModLevelSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsomLift
open NumberField Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.IsomLift.exists_isomMod [Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)] (Λ : GenLat E n) (hU : Λ.Unimod)
    {M : ℕ} (hM : 0 < M) : ∃ io : Λ.La →ₗ[𝓞 E] StdMod E n M, IsIsomMod Λ M io := by sorry
