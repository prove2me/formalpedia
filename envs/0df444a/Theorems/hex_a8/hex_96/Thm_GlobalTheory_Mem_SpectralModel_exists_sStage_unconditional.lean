-- Prove2me | Theorems.hex_a8.hex_96.Thm_GlobalTheory_Mem_SpectralModel_exists_sStage_unconditional
-- name    : GlobalTheory.Mem.SpectralModel.exists_sStage_unconditional
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:18:28.803338+00:00
-- url     : https://prove2.me/theorems/a896fc69-7b06-5949-a127-a7d18aac2577
-- title:
--   Spectral Model: exists s Stage unconditional
-- statement:
--   The Spectral Model construction uses the exists s Stage unconditional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsSStageUnconditional.lean#L318-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsSStageUnconditional.lean#L318-L354

import Mathlib
import Definitions.hex_02.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SCuIsom
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_4d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsBaseTwoWords
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SpectralModel
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Loc NumberField IsDedekindDomain

theorem GlobalTheory.Mem.SpectralModel.exists_sStage_unconditional (n : ℕ) (hn : 0 < n) :
    ∃ (B : Base) (C : Cols B) (W : RowsRest B C) (S : SStage B C W),
      Fintype.card B.Word = 2 ^ (B.R.k - 2) ∧ 3 ≤ B.R.k - 2 ∧ W.Drows = n ∧ Module.finrank ℂ S.s.HH = 2 * n ∧
      (∀ u, Nontrivial (S.s.Cu u)) ∧ (∀ u, S.s.Pu u ≠ 0) ∧ ∀ u u', Nonempty (S.s.Term u u') := by sorry
