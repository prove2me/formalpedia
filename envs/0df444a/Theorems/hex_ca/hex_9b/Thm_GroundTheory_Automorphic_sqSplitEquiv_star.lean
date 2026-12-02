-- Prove2me | Theorems.hex_ca.hex_9b.Thm_GroundTheory_Automorphic_sqSplitEquiv_star
-- name    : GroundTheory.Automorphic.sqSplitEquiv_star
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:11:14.322281+00:00
-- url     : https://prove2.me/theorems/ca9bf75a-53f5-5283-a153-5a4a9be66f7a
-- title:
--   Automorphic: sq Split Equiv star
-- statement:
--   The Automorphic construction uses the sq Split Equiv star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L94-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L94-L104

import Mathlib
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Automorphic.sqSplitEquiv_star (h2 : (2 : F) ≠ 0) {d r : F} (hr : r ≠ 0) (hd : r ^ 2 = d)
    (z : QuadraticAlgebra F d 0) :
    sqSplitEquiv h2 hr hd (conjHom F (QuadraticAlgebra F d 0) z) =
      conjHom F (F × F) (sqSplitEquiv h2 hr hd z) := by sorry
