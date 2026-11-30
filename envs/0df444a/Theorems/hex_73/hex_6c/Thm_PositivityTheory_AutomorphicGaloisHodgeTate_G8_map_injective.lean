-- Prove2me | Theorems.hex_73.hex_6c.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_map_injective
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.map_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:21:56.283378+00:00
-- url     : https://prove2.me/theorems/736cfb48-8d58-4caf-98fb-0acdc0da141b
-- title:
--   G8: map injective
-- statement:
--   The G8 construction uses the map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/MemRangeOfSol.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/MemRangeOfSol.lean#L31-L39

import Mathlib
import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
variable {k C : Type*} [Field k] [Field C] [Algebra k C]

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.map_injective {m d : Type*} [Fintype m] [Fintype d] (B : Matrix m d k) (h : Function.Injective B.mulVec) :
    Function.Injective (B.map (algebraMap k C)).mulVec := by sorry
