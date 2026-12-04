-- Prove2me | Theorems.hex_55.hex_8a.Thm_P2M_GlobalTheory_ParsevalRootsOfUnity_norm_eq_one_of_pow_eq_one__8c99ff0e6633
-- name    : P2M_GlobalTheory_ParsevalRootsOfUnity_norm_eq_one_of_pow_eq_one__8c99ff0e6633
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:05:37.623758+00:00
-- url     : https://prove2.me/theorems/558a9a8c-6aff-51c1-8b7c-d961f388e06d
-- title:
--   P2 M Global Theory Parseval Roots Of Unity norm eq one of pow eq one  8c99ff0e6633: P2 M Global Theory Parseval Roots Of Unity norm eq one of pow eq one  8c99ff0e6633
-- statement:
--   The P2 M Global Theory Parseval Roots Of Unity norm eq one of pow eq one  8c99ff0e6633 construction uses the P2 M Global Theory Parseval Roots Of Unity norm eq one of pow eq one  8c99ff0e6633 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNormSqLeOfRootOfUnityAddCharCombination.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNormSqLeOfRootOfUnityAddCharCombination.lean#L20-L21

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

theorem P2M_GlobalTheory_ParsevalRootsOfUnity_norm_eq_one_of_pow_eq_one__8c99ff0e6633 (z : ℂ) (m : ℕ) (hm : 0 < m) (h : z ^ m = 1) : ‖z‖ = 1 := by sorry

alias «GlobalTheory».«ParsevalRootsOfUnity».«norm_eq_one_of_pow_eq_one'» := P2M_GlobalTheory_ParsevalRootsOfUnity_norm_eq_one_of_pow_eq_one__8c99ff0e6633
