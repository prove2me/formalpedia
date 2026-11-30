-- Prove2me | Theorems.hex_74.hex_74.Thm_LateralTheory_DivDb_TangentDegree_aeval_self_eq_ev
-- name    : LateralTheory.DivDb.TangentDegree.aeval_self_eq_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:49:44.989204+00:00
-- url     : https://prove2.me/theorems/747440a0-bd94-4083-a4e8-4de7746ae376
-- title:
--   Tangent Degree: aeval self eq ev
-- statement:
--   The Tangent Degree construction uses the aeval self eq ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentDegree.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentDegree.lean#L10-L11

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_0c.hex_5f.Def_Development_EtaleCohomology_DivisorCycles_TangentDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TangentDegree
open LateralTheory.DivDb
variable {C : Type} [Field C]

theorem LateralTheory.DivDb.TangentDegree.aeval_self_eq_ev {N : ℕ} (x : Mat C N) (f : MP C N) :
    MvPolynomial.aeval (fun p : Fin N × Fin N => x p.1 p.2) f = ev x f := by sorry
