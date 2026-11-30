-- Prove2me | Theorems.hex_9b.hex_2a.Thm_P2M_GlobalTheory_PadicLogUnits_norm_unit_pow_sub_one__52cc13cc38a5
-- name    : P2M_GlobalTheory_PadicLogUnits_norm_unit_pow_sub_one__52cc13cc38a5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:49:40.566496+00:00
-- url     : https://prove2.me/theorems/9b2ac997-cdf9-5e43-8165-b75db42c27ba
-- title:
--   P2 M Global Theory Padic Log Units norm unit pow sub one  52cc13cc38a5: P2 M Global Theory Padic Log Units norm unit pow sub one  52cc13cc38a5
-- statement:
--   The P2 M Global Theory Padic Log Units norm unit pow sub one  52cc13cc38a5 construction uses the P2 M Global Theory Padic Log Units norm unit pow sub one  52cc13cc38a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L179-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L179-L180

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.PadicLogUnits
variable {l : ℕ} [hl : Fact l.Prime]

theorem P2M_GlobalTheory_PadicLogUnits_norm_unit_pow_sub_one__52cc13cc38a5 {u : ℚ_[l]} (hu : ‖u‖ = 1) : ‖u ^ (l * (l - 1)) - 1‖ ≤ 1 / 3 := by sorry

alias «GlobalTheory».«PadicLogUnits».«norm_unit_pow_sub_one'» := P2M_GlobalTheory_PadicLogUnits_norm_unit_pow_sub_one__52cc13cc38a5
