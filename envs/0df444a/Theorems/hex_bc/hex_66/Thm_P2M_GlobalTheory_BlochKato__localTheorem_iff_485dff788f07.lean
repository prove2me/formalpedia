-- Prove2me | Theorems.hex_bc.hex_66.Thm_P2M_GlobalTheory_BlochKato__localTheorem_iff_485dff788f07
-- name    : P2M_GlobalTheory_BlochKato__localTheorem_iff_485dff788f07
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:43:10.207335+00:00
-- url     : https://prove2.me/theorems/bc667de6-ad83-52eb-8582-c0aa65e1739e
-- title:
--   P2 M Global Theory Bloch Kato  local Theorem iff 485dff788f07: P2 M Global Theory Bloch Kato  local Theorem iff 485dff788f07
-- statement:
--   The P2 M Global Theory Bloch Kato  local Theorem iff 485dff788f07 construction uses the P2 M Global Theory Bloch Kato  local Theorem iff 485dff788f07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualityDimOfLocalTheorem.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualityDimOfLocalTheorem.lean#L9-L14

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_7d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualityDimOfLocalTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BlochKato₂
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions

theorem P2M_GlobalTheory_BlochKato__localTheorem_iff_485dff788f07 (D : D7) : LocalSituation.Conclusion5 D ↔ BlochKatoReduction.adm3 D ∧
    ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l),
      LocalSituation.bkARightExact ((D.loc l).PD K) ∧ LocalSituation.bkC ((D.loc l).PD K) := by sorry

alias «GlobalTheory».«BlochKato₂».«localTheorem_iff» := P2M_GlobalTheory_BlochKato__localTheorem_iff_485dff788f07
