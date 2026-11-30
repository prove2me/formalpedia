-- Prove2me | Theorems.hex_51.hex_99.Thm_GlobalTheory_DiffQuot_sm_dsig
-- name    : GlobalTheory.DiffQuot.sm_dsig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:36:43.765144+00:00
-- url     : https://prove2.me/theorems/5199fc42-5ab0-5e4f-ba98-81a95f57331a
-- title:
--   Diff Quot: sm dsig
-- statement:
--   The Diff Quot construction uses the sm dsig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L130-L132

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_ee.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EquivariantSubspace
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_f1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiffQuotientBesselMapTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf Filter Topology
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.DiffQuot
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]

theorem GlobalTheory.DiffQuot.sm_dsig {σ : Mat k r → (H →L[ℂ] H)} (hσ : IsURepOn (GG k r) σ) {v : H} (hv : IsSmoothVec σ v)
    {Y : Mat k r} (hY : InLieHpk k r Y) : IsSmoothVec σ (dsig σ Y v) := by sorry
