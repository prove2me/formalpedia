-- Prove2me | Theorems.hex_b5.hex_fb.Thm_GlobalTheory_ParsevalRootsOfUnity_isIntegral_of_pow_eq_one
-- name    : GlobalTheory.ParsevalRootsOfUnity.isIntegral_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:05:27.865509+00:00
-- url     : https://prove2.me/theorems/b5fbae5c-0d74-5a9d-b8bf-8c9a2dd48a69
-- title:
--   Parseval Roots Of Unity: is Integral of pow eq one
-- statement:
--   The Parseval Roots Of Unity construction uses the is Integral of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNormSqLeOfRootOfUnityAddCharCombination.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNormSqLeOfRootOfUnityAddCharCombination.lean#L12-L14

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNormSqLeOfRootOfUnityAddCharCombination
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory GlobalTheory.ParsevalRootsOfUnity

theorem GlobalTheory.ParsevalRootsOfUnity.isIntegral_of_pow_eq_one {R : Type} [CommRing R] (z : R) (m : ℕ) (hm : 0 < m)
    (h : z ^ m = 1) : IsIntegral ℤ z := by sorry
