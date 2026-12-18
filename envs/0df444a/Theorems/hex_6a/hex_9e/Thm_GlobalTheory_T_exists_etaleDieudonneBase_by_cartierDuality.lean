-- Prove2me | Theorems.hex_6a.hex_9e.Thm_GlobalTheory_T_exists_etaleDieudonneBase_by_cartierDuality
-- name    : GlobalTheory.T.exists_etaleDieudonneBase_by_cartierDuality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T03:45:24.300368+00:00
-- url     : https://prove2.me/theorems/6a9e1a08-308d-5927-b068-6d91e69f4b92
-- title:
--   T: exists etale Dieudonne Base by cartier Duality
-- statement:
--   The T construction uses the exists etale Dieudonne Base by cartier Duality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleDieudonneBaseByCartierDualityStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleDieudonneBaseByCartierDualityStatement.lean#L7-L8

import Mathlib
import Definitions.hex_80.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleDieudonneBaseByCartierDuality
import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_31.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleDieudonneBaseByCartierDualityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_etaleDieudonneBase_by_cartierDuality : ∀ (p : ℕ) [Fact p.Prime] (Bc : GlobalTheory.Dieu.Base p (fun _ _ G => G.IsConn)), ∃ Be : GlobalTheory.Dieu.Base p (fun _ _ G => G.IsEt), Be.EtDual Bc := by sorry
