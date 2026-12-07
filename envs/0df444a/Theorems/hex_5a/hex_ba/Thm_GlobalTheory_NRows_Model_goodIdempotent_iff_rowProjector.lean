-- Prove2me | Theorems.hex_5a.hex_ba.Thm_GlobalTheory_NRows_Model_goodIdempotent_iff_rowProjector
-- name    : GlobalTheory.NRows.Model.goodIdempotent_iff_rowProjector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:22:00.766485+00:00
-- url     : https://prove2.me/theorems/5abab629-e012-5b7f-87c8-d93cf7bcc914
-- title:
--   Model: good Idempotent iff row Projector
-- statement:
--   The Model construction uses the good Idempotent iff row Projector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/UnitaryRealisationReadingOfIdempotentActsViaLeve.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/UnitaryRealisationReadingOfIdempotentActsViaLeve.lean#L60-L62

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy

theorem GlobalTheory.NRows.Model.goodIdempotent_iff_rowProjector (D : D7) : GoodIdempotentFixesLocalisationForms D ↔ ∀ (i : D.nd.Loc) (σ' : D.ntypes.Par),
    ∀ F ∈ D.ntypes.MtPar (D.nd.mu i) (D.nd.j i) σ', D.ntypes.goodPar σ' → D.what₂.eMt (D.nd.mu i) (D.nd.j i) F = F := by sorry
