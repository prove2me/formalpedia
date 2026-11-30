-- Prove2me | Theorems.hex_d2.hex_73.Thm_GlobalTheory_DiffQuot_cw_tendsto
-- name    : GlobalTheory.DiffQuot.cw_tendsto
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:54:18.366175+00:00
-- url     : https://prove2.me/theorems/d2731d09-f135-562b-990a-110a17282170
-- title:
--   Diff Quot: cw tendsto
-- statement:
--   The Diff Quot construction uses the cw tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L293-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L293-L305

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

theorem GlobalTheory.DiffQuot.cw_tendsto {σ : Mat k r → (H →L[ℂ] H)} {V : Type} [NormedAddCommGroup V] {Bm : H → V}
    (hB : IsCWCont (k := k) (r := r) σ Bm) {α : Type} {l : Filter α} {u : α → H}
    (hu : ∀ᶠ a in l, IsSmoothVec σ (u a))
    (h : ∀ W : List (Mat k r), (∀ X ∈ W, InLieHpk k r X) → Tendsto (fun a => dsigW σ W (u a)) l (𝓝 0)) :
    Tendsto (fun a => Bm (u a)) l (𝓝 0) := by sorry
