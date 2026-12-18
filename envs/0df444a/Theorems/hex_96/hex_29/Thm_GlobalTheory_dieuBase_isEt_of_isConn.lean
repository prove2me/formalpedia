-- Prove2me | Theorems.hex_96.hex_29.Thm_GlobalTheory_dieuBase_isEt_of_isConn
-- name    : GlobalTheory.dieuBase_isEt_of_isConn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:34:33.70491+00:00
-- url     : https://prove2.me/theorems/96292333-f917-5122-9d74-7eeb745d9e3f
-- title:
--   Global Theory: dieu Base is Et of is Conn
-- statement:
--   The Global Theory construction uses the dieu Base is Et of is Conn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleDieudonneBaseByCartierDuality.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleDieudonneBaseByCartierDuality.lean#L6-L9

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_11.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtDualOfConn
import Definitions.hex_80.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleDieudonneBaseByCartierDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.PDiv GlobalTheory.PDivGroup

theorem GlobalTheory.dieuBase_isEt_of_isConn :
    ∀ (p : ℕ) [Fact p.Prime] (Bc : GlobalTheory.Dieu.Base p (fun _ _ G => G.IsConn)),
      ∃ Be : GlobalTheory.Dieu.Base p (fun _ _ G => G.IsEt), Be.EtDual Bc := by sorry
