-- Prove2me | Theorems.hex_80.hex_c3.Thm_GroundTheory_Automorphic_isCongr_map_iff
-- name    : GroundTheory.Automorphic.isCongr_map_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:11:00.192336+00:00
-- url     : https://prove2.me/theorems/80c37752-60cc-5f38-980b-e4a94320658c
-- title:
--   Automorphic: is Congr map iff
-- statement:
--   The Automorphic construction uses the is Congr map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L18-L28

import Mathlib
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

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
variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Automorphic.isCongr_map_iff (e : A ≃+* B) {s : A →+* A} {t : B →+* B} (he : ∀ x, e (s x) = t (e x))
    {H H' : Matrix ι ι A} : IsCongr t (H.map e) (H'.map e) ↔ IsCongr s H H' := by sorry
