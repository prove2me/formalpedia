-- Prove2me | Theorems.hex_97.hex_14.Thm_GlobalTheory_GraphLocal_isUnit_toQ_iff
-- name    : GlobalTheory.GraphLocal.isUnit_toQ_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:52:44.541921+00:00
-- url     : https://prove2.me/theorems/971425f4-3712-58a0-b89b-e34dd43d01a7
-- title:
--   Graph Local: is Unit to Q iff
-- statement:
--   The Graph Local construction uses the is Unit to Q iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToQMemMaximalIdealIff.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToQMemMaximalIdealIff.lean#L140-L147

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens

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
open scoped TensorProduct
open GlobalTheory GlobalTheory.GraphLocal
open GlobalTheory.FieldPair
variable {K κ' : Type} [Field K] [Field κ'] [Algebra ℂ K] [Algebra ℂ κ']
variable {κ : Type} [Field κ] [Algebra ℂ κ]
variable {L : Type} [Field L] [Algebra (K ⊗[ℂ] κ') L]
variable {A : Subalgebra ℂ K} (𝔭 : Ideal (tens (κ' := κ') A)) [𝔭.IsPrime]
  (hinj : Function.Injective (algebraMap (K ⊗[ℂ] κ') L))
include hinj

theorem GlobalTheory.GraphLocal.isUnit_toQ_iff {b : tens (κ' := κ') A} : IsUnit (toQ (L := L) 𝔭 b) ↔ b ∉ 𝔭 := by sorry
