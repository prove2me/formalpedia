-- Prove2me | Theorems.hex_90.hex_31.Thm_P2M_GroundTheory_PAdicHodge_nnnorm_multiset_prod__9d0606de866e
-- name    : P2M_GroundTheory_PAdicHodge_nnnorm_multiset_prod__9d0606de866e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:55:30.214563+00:00
-- url     : https://prove2.me/theorems/90314665-5527-504b-b18f-d546e97011c4
-- title:
--   P2 M Ground Theory PAdic Hodge nnnorm multiset prod  9d0606de866e: P2 M Ground Theory PAdic Hodge nnnorm multiset prod  9d0606de866e
-- statement:
--   The P2 M Ground Theory PAdic Hodge nnnorm multiset prod  9d0606de866e construction uses the P2 M Ground Theory PAdic Hodge nnnorm multiset prod  9d0606de866e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRootPoly.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRootPoly.lean#L21-L24

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Polynomial
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem P2M_GroundTheory_PAdicHodge_nnnorm_multiset_prod__9d0606de866e (m : Multiset F) : ‖m.prod‖₊ = (m.map fun a => ‖a‖₊).prod := by sorry

alias «GroundTheory».«PAdicHodge».«nnnorm_multiset_prod'» := P2M_GroundTheory_PAdicHodge_nnnorm_multiset_prod__9d0606de866e
