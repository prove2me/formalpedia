-- Prove2me | Theorems.hex_d1.hex_34.Thm_GlobalTheory_LieIndex_le_colon_smul
-- name    : GlobalTheory.LieIndex.le_colon_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:06:48.934292+00:00
-- url     : https://prove2.me/theorems/d134a0fd-3971-5d02-a984-eaf034dec078
-- title:
--   Lie Index: le colon smul
-- statement:
--   The Lie Index construction uses the le colon smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L30-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L30-L76

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.LieIndex.le_colon_smul {A B : Submodule (𝓞 K) V} (hAB : A ≤ B) (hB : B.FG) (ω : V) (hω : ∀ b ∈ B, ∃ c : K, c • ω = b) :
    A ≤ A.colon B • B := by sorry
