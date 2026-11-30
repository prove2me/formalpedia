-- Prove2me | Theorems.hex_59.hex_3c.Thm_GlobalTheory_DiffQuot_inner_map
-- name    : GlobalTheory.DiffQuot.inner_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:12:43.926156+00:00
-- url     : https://prove2.me/theorems/593c2784-44eb-47d1-8b2a-5b038b01e7a1
-- title:
--   Diff Quot: inner map
-- statement:
--   The Diff Quot construction uses the inner map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L136-L139

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_ee.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EquivariantSubspace
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_f1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiffQuotientBesselMapTendsto
import Theorems.hex_f4.hex_07.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inner_map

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
omit [CompleteSpace H]

theorem GlobalTheory.DiffQuot.inner_map {σ : Mat k r → (H →L[ℂ] H)} (hσ : IsURepOn (GG k r) σ) {g : Mat k r} (hg : g ∈ GG k r) (v w : H) :
    ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ := by sorry
