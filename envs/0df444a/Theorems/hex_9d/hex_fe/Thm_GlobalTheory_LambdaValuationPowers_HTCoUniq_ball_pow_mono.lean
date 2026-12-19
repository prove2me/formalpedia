-- Prove2me | Theorems.hex_9d.hex_fe.Thm_GlobalTheory_LambdaValuationPowers_HTCoUniq_ball_pow_mono
-- name    : GlobalTheory.LambdaValuationPowers.HTCoUniq.ball_pow_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:25:45.369922+00:00
-- url     : https://prove2.me/theorems/9dfef995-f618-58bc-a604-8bcf8c8fae3f
-- title:
--   HTCo Uniq: ball pow mono
-- statement:
--   The HTCo Uniq construction uses the ball pow mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L29-L32

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Definitions.hex_a7.hex_cb.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ExistsApplyEqOfMemDec
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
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

theorem GlobalTheory.LambdaValuationPowers.HTCoUniq.ball_pow_mono {p : K} (hp : ‖p‖ < 1) {i k : ℕ} (h : i ≤ k) {z : K} (hz : z ∈ ball (p ^ k)) : z ∈ ball (p ^ i) := by sorry
