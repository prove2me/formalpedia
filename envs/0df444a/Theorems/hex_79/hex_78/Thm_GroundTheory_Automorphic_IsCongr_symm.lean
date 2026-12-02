-- Prove2me | Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
-- name    : GroundTheory.Automorphic.IsCongr.symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:57:25.499307+00:00
-- url     : https://prove2.me/theorems/797801f7-46f8-5435-ae0a-65d42e6d758a
-- title:
--   Is Congr: symm
-- statement:
--   The Is Congr construction uses the symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L153-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L153-L163

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm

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
open Module Matrix TensorProduct
variable {A : Type*} [CommRing A] (s : A →+* A) {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {s}

theorem GroundTheory.Automorphic.IsCongr.symm {H H' : Matrix ι ι A} (h : IsCongr s H H') :
    IsCongr s H' H := by sorry
