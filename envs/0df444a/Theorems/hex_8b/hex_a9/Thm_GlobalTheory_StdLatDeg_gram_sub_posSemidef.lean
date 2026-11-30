-- Prove2me | Theorems.hex_8b.hex_a9.Thm_GlobalTheory_StdLatDeg_gram_sub_posSemidef
-- name    : GlobalTheory.StdLatDeg.gram_sub_posSemidef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:11:18.640705+00:00
-- url     : https://prove2.me/theorems/8ba9d4e8-530b-5cc1-9be3-0fc20ac15f71
-- title:
--   Std Lat Deg: gram sub pos Semidef
-- statement:
--   The Std Lat Deg construction uses the gram sub pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeStdSublatticeNonpos.lean#L64-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeStdSublatticeNonpos.lean#L64-L78

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.StdLatDeg
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.StdLatDeg.gram_sub_posSemidef {n : ℕ} (i : Fin n) (σ : K →+* ℂ) {r : ℕ} (v : Fin r → Fin n → K) :
    ((stdHerm K n).gram σ v - (stdHerm K 1).gram σ (coord K i ∘ v)).PosSemidef := by sorry
