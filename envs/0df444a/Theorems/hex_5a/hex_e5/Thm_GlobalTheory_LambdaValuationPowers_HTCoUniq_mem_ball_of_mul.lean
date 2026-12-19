-- Prove2me | Theorems.hex_5a.hex_e5.Thm_GlobalTheory_LambdaValuationPowers_HTCoUniq_mem_ball_of_mul
-- name    : GlobalTheory.LambdaValuationPowers.HTCoUniq.mem_ball_of_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:34:41.755927+00:00
-- url     : https://prove2.me/theorems/5ae5bc8d-d109-5b9c-839a-7772cbf406ea
-- title:
--   HTCo Uniq: mem ball of mul
-- statement:
--   The HTCo Uniq construction uses the mem ball of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L34-L40

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Definitions.hex_a7.hex_cb.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ExistsApplyEqOfMemDec
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers GlobalTheory.LambdaValuationPowers.HTCoUniq
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.LambdaValuationPowers.HTCoUniq.mem_ball_of_mul {p : K} (hp0 : p ≠ 0) {a k : ℕ} (h : a ≤ k) {u z : K} (hu : ‖p ^ a‖ ≤ ‖u‖)
    (hz : u * z ∈ ball (p ^ k)) : z ∈ ball (p ^ (k - a)) := by sorry
