-- Prove2me | Theorems.hex_d7.hex_f0.Thm_GroundTheory_Automorphic_isCongr_of_eq_sq
-- name    : GroundTheory.Automorphic.isCongr_of_eq_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:11:11.099667+00:00
-- url     : https://prove2.me/theorems/d7f0a5d9-a136-524e-bb6b-0dbc1c3f734e
-- title:
--   Automorphic: is Congr of eq sq
-- statement:
--   The Automorphic construction uses the is Congr of eq sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L106-L119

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

theorem GroundTheory.Automorphic.isCongr_of_eq_sq (h2 : (2 : F) ≠ 0) {d r : F} (hr : r ≠ 0) (hd : r ^ 2 = d)
    {H H' : Matrix ι ι (QuadraticAlgebra F d 0)}
    (hH : IsHermitianFor (conjHom F (QuadraticAlgebra F d 0)) H)
    (hH' : IsHermitianFor (conjHom F (QuadraticAlgebra F d 0)) H')
    (hu : IsUnit H.det) (hu' : IsUnit H'.det) :
    IsCongr (conjHom F (QuadraticAlgebra F d 0)) H H' := by sorry
