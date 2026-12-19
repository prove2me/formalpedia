-- Prove2me | Theorems.hex_56.hex_64.Thm_GlobalTheory_Ord2_mem_coefO_of_memE_norm_le_one
-- name    : GlobalTheory.Ord2.mem_coefO_of_memE_norm_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T10:11:07.52096+00:00
-- url     : https://prove2.me/theorems/56646eef-4bd5-5727-9970-a3ea9bd90de7
-- title:
--   Ord2: mem coef O of mem E norm le one
-- statement:
--   The Ord2 construction uses the mem coef O of mem E norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemIntegersOfNormLeOne.lean#L35-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemIntegersOfNormLeOne.lean#L35-L99

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_b9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffNormLeOne
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.mem_coefO_of_memE_norm_le_one : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (x : Qbar l),
    MemE c x → ‖x‖ ≤ 1 → x ∈ c.O := by sorry
