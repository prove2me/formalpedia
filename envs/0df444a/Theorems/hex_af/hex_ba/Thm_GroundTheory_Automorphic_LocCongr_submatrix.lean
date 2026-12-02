-- Prove2me | Theorems.hex_af.hex_ba.Thm_GroundTheory_Automorphic_LocCongr_submatrix
-- name    : GroundTheory.Automorphic.LocCongr.submatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T13:04:55.009885+00:00
-- url     : https://prove2.me/theorems/afba472c-a107-54c9-aecb-d8b3edbbee4f
-- title:
--   Loc Congr: submatrix
-- statement:
--   The Loc Congr construction uses the submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianHasse.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianHasse.lean#L67-L72

import Mathlib
import Definitions.hex_66.hex_2b.Def_GroundTheory_AutomorphicForms_HermitianValues
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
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
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Global
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] [Algebra K R]

theorem GroundTheory.Automorphic.LocCongr.submatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    {H H' : Matrix ι ι E} (h : LocCongr K R H H') :
    LocCongr K R (H.submatrix e e) (H'.submatrix e e) := by sorry
