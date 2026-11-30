-- Prove2me | Theorems.hex_a9.hex_e0.Thm_P2M_LateralTheory_DivDb_DenseAlg__sep_of_roots_7c2897f05526
-- name    : P2M_LateralTheory_DivDb_DenseAlg__sep_of_roots_7c2897f05526
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:05.22285+00:00
-- url     : https://prove2.me/theorems/a9e0c79a-f25f-5d8c-87d4-e596b22e27cb
-- title:
--   P2 M Lateral Theory Div Db Dense Alg  sep of roots 7c2897f05526: P2 M Lateral Theory Div Db Dense Alg  sep of roots 7c2897f05526
-- statement:
--   The P2 M Lateral Theory Div Db Dense Alg  sep of roots 7c2897f05526 construction uses the P2 M Lateral Theory Div Db Dense Alg  sep of roots 7c2897f05526 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DenseAlg2.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DenseAlg2.lean#L23-L38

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

theorem P2M_LateralTheory_DivDb_DenseAlg__sep_of_roots_7c2897f05526 {n : ℕ} (q : C[X]) (hm : q.Monic) (hd : q.natDegree = n) (l : Fin n → C)
    (hl : Function.Injective l) (hr : ∀ j, q.IsRoot (l j)) : q.Separable := by sorry

alias «LateralTheory».«DivDb».«DenseAlg₂».«sep_of_roots» := P2M_LateralTheory_DivDb_DenseAlg__sep_of_roots_7c2897f05526
