-- Prove2me | Theorems.hex_c4.hex_e9.Thm_GlobalTheory_StdLatDeg_deg_le_zero_of_support
-- name    : GlobalTheory.StdLatDeg.deg_le_zero_of_support
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:11:17.962969+00:00
-- url     : https://prove2.me/theorems/c4e960c1-c7ae-5bcc-992f-cdf30c8c7f99
-- title:
--   Std Lat Deg: deg le zero of support
-- statement:
--   The Std Lat Deg construction uses the deg le zero of support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeStdSublatticeNonpos.lean#L80-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeStdSublatticeNonpos.lean#L80-L107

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

theorem GlobalTheory.StdLatDeg.deg_le_zero_of_support {n : ℕ} (S : Finset (Fin n)) :
    ∀ W : Submodule (𝓞 K) (Fin n → K), W ≤ stdLat K n → (∀ x ∈ W, ∀ k, k ∉ S → x k = 0) →
      deg (stdHerm K n) W ≤ 0 := by sorry
