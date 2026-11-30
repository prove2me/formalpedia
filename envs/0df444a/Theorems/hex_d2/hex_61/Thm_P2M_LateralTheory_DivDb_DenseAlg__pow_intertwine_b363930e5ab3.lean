-- Prove2me | Theorems.hex_d2.hex_61.Thm_P2M_LateralTheory_DivDb_DenseAlg__pow_intertwine_b363930e5ab3
-- name    : P2M_LateralTheory_DivDb_DenseAlg__pow_intertwine_b363930e5ab3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:06.493627+00:00
-- url     : https://prove2.me/theorems/d261a91d-983d-50bd-90f5-572012a58e37
-- title:
--   P2 M Lateral Theory Div Db Dense Alg  pow intertwine b363930e5ab3: P2 M Lateral Theory Div Db Dense Alg  pow intertwine b363930e5ab3
-- statement:
--   The P2 M Lateral Theory Div Db Dense Alg  pow intertwine b363930e5ab3 construction uses the P2 M Lateral Theory Div Db Dense Alg  pow intertwine b363930e5ab3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DenseAlg2.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DenseAlg2.lean#L10-L15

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

theorem P2M_LateralTheory_DivDb_DenseAlg__pow_intertwine_b363930e5ab3 {N n : ℕ} (y : Mat C N) (z : Mat C n) (T : Matrix (Fin N) (Fin n) C)
    (h : y * T = T * z) : ∀ k : ℕ, y ^ k * T = T * z ^ k
  := by sorry

alias «LateralTheory».«DivDb».«DenseAlg₂».«pow_intertwine» := P2M_LateralTheory_DivDb_DenseAlg__pow_intertwine_b363930e5ab3
