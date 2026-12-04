-- Prove2me | Theorems.hex_b2.hex_eb.Thm_GlobalTheory_ParsevalRootsOfUnity_mem_Qbar_of_pow_eq_one
-- name    : GlobalTheory.ParsevalRootsOfUnity.mem_Qbar_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:03:58.432751+00:00
-- url     : https://prove2.me/theorems/b2ebaa2f-58a0-5546-9dd4-48cfd9ff441f
-- title:
--   Parseval Roots Of Unity: mem Qbar of pow eq one
-- statement:
--   The Parseval Roots Of Unity construction uses the mem Qbar of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNormSqLeOfRootOfUnityAddCharCombination.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNormSqLeOfRootOfUnityAddCharCombination.lean#L16-L18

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

theorem GlobalTheory.ParsevalRootsOfUnity.mem_Qbar_of_pow_eq_one (z : ℂ) (m : ℕ) (hm : 0 < m) (h : z ^ m = 1) : z ∈ Qbar := by sorry
