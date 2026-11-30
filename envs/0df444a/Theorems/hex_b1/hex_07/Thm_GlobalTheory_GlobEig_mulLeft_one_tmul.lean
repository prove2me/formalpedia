-- Prove2me | Theorems.hex_b1.hex_07.Thm_GlobalTheory_GlobEig_mulLeft_one_tmul
-- name    : GlobalTheory.GlobEig.mulLeft_one_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:48.223425+00:00
-- url     : https://prove2.me/theorems/b107f9ab-5ad0-5132-aa7c-e0c1d094e423
-- title:
--   Glob Eig: mul Left one tmul
-- statement:
--   The Glob Eig construction uses the mul Left one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L47-L51

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.GlobEig

theorem GlobalTheory.GlobEig.mulLeft_one_tmul (k L R : Type) [Field k] [Field L] [Algebra k L] [Ring R] [Algebra k R] (a : R) :
    LinearMap.mulLeft L ((1 : L) ⊗ₜ[k] a) = (LinearMap.mulLeft k a).baseChange L := by sorry
