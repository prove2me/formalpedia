-- Prove2me | Theorems.hex_4a.hex_e5.Thm_GlobalTheory_PsCo_DMComm_dM_inr
-- name    : GlobalTheory.PsCo.DMComm.dM_inr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:16:54.949433+00:00
-- url     : https://prove2.me/theorems/4ae5433d-fff2-501f-9624-3753b8e81aca
-- title:
--   DMComm: d M inr
-- statement:
--   The DMComm construction uses the d M inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarMSingle.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarMSingle.lean#L36-L48

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_20.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarMSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.DMComm
variable {n : ℕ}

theorem GlobalTheory.PsCo.DMComm.dM_inr (ε : Fin n → Bool) (x : Mode ε) (i j : Fin n) :
    dM ε x (X (Sum.inr (i, j))) = (if j = x.1.2 then X (Sum.inr (i, x.1.1)) else 0)
      - (if i = x.1.1 then X (Sum.inr (x.1.2, j)) else 0) := by sorry
