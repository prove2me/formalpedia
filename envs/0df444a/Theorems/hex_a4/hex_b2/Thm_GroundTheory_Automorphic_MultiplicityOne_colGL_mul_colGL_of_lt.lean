-- Prove2me | Theorems.hex_a4.hex_b2.Thm_GroundTheory_Automorphic_MultiplicityOne_colGL_mul_colGL_of_lt
-- name    : GroundTheory.Automorphic.MultiplicityOne.colGL_mul_colGL_of_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:07.159671+00:00
-- url     : https://prove2.me/theorems/a4b2788a-8da5-521c-8be7-b5e99d8fd7c4
-- title:
--   Multiplicity One: col GL mul col GL of lt
-- statement:
--   The Multiplicity One construction uses the col GL mul col GL of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L70-L78

import Mathlib
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {n : ℕ} {R : Type*} [CommRing R]

theorem GroundTheory.Automorphic.MultiplicityOne.colGL_mul_colGL_of_lt {k j : ℕ} (hkj : k < j) (x : Fin k → R) (y : Fin j → R) :
    (colGL k x : GL (Fin n) R) * colGL j y = colGL j (y + colShift hkj x y) * colGL k x := by sorry
