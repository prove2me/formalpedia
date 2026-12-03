-- Prove2me | Theorems.hex_62.hex_1a.Thm_GroundTheory_Global_exists_frobeniusPoint_eq
-- name    : GroundTheory.Global.exists_frobeniusPoint_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T00:59:35.829365+00:00
-- url     : https://prove2.me/theorems/621a96e8-37d5-5591-b957-9a291bb4ed8b
-- title:
--   Global: exists frobenius Point eq
-- statement:
--   The Global construction uses the exists frobenius Point eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/InseparableFrobeniusFactor.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/InseparableFrobeniusFactor.lean#L16-L25

import Mathlib
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
omit [E.IsElliptic]

theorem GroundTheory.Global.exists_frobeniusPoint_eq {L : Type*} [Field L] [Algebra F L] [CharP L p] [PerfectRing L p]
    (P : ((frobeniusTwist E p).baseChange L).toAffine.Point) :
    ∃ R : (E.baseChange L).toAffine.Point, frobeniusPoint E p L R = P := by sorry
