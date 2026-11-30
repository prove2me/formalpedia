-- Prove2me | Theorems.hex_9b.hex_e9.Thm_P2M_LateralTheory_DivDb_DenseAlg__isRoot_of_aeval_1dc4515a5efb
-- name    : P2M_LateralTheory_DivDb_DenseAlg__isRoot_of_aeval_1dc4515a5efb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:04.190251+00:00
-- url     : https://prove2.me/theorems/9be999ce-131f-543c-9e10-cf40a866cd19
-- title:
--   P2 M Lateral Theory Div Db Dense Alg  is Root of aeval 1dc4515a5efb: P2 M Lateral Theory Div Db Dense Alg  is Root of aeval 1dc4515a5efb
-- statement:
--   The P2 M Lateral Theory Div Db Dense Alg  is Root of aeval 1dc4515a5efb construction uses the P2 M Lateral Theory Div Db Dense Alg  is Root of aeval 1dc4515a5efb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DenseAlg2.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DenseAlg2.lean#L40-L46

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ba.hex_6c.Def_Development_EtaleCohomology_DivisorCycles_DenseAlg2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DenseAlg₂
open LateralTheory.DivDb
variable {C : Type} [Field C]

theorem P2M_LateralTheory_DivDb_DenseAlg__isRoot_of_aeval_1dc4515a5efb {N : ℕ} (y : Mat C N) (q : C[X]) (hq : aeval y q = 0) (l : C)
    (hl : y.charpoly.IsRoot l) : q.IsRoot l := by sorry

alias «LateralTheory».«DivDb».«DenseAlg₂».«isRoot_of_aeval» := P2M_LateralTheory_DivDb_DenseAlg__isRoot_of_aeval_1dc4515a5efb
