-- Prove2me | Theorems.hex_86.hex_0f.Thm_GlobalTheory_PsCo_Cw2a_dM_X_inl_entry
-- name    : GlobalTheory.PsCo.Cw2a.dM_X_inl_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:15:53.498598+00:00
-- url     : https://prove2.me/theorems/860f98bb-375d-596e-8d58-cf618736799a
-- title:
--   Cw2a: d M X inl entry
-- statement:
--   The Cw2a construction uses the d M X inl entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DMBlockEntries.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DMBlockEntries.lean#L7-L25

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_93.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMBlockEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Cw2a

theorem GlobalTheory.PsCo.Cw2a.dM_X_inl_entry {n : ℕ} (ε : Fin n → Bool) (x : Mode ε) (a b : Fin n) :
    dM ε x (X (Sum.inl (a, b))) =
      (if x.1.1 = b then X (Sum.inl (a, x.1.2)) else 0) - (if a = x.1.2 then X (Sum.inl (x.1.1, b)) else 0) := by sorry
