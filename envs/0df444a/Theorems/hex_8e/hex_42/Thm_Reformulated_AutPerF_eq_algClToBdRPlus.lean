-- Prove2me | Theorems.hex_8e.hex_42.Thm_Reformulated_AutPerF_eq_algClToBdRPlus
-- name    : Reformulated.AutPerF.eq_algClToBdRPlus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:26:31.485499+00:00
-- url     : https://prove2.me/theorems/8e425ab3-5c98-5bab-8816-bb6d12068f3e
-- title:
--   Aut Per F: eq alg Cl To Bd RPlus
-- statement:
--   The Aut Per F construction uses the eq alg Cl To Bd RPlus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/PadicField.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/PadicField.lean#L120-L125

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f0.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Residue
import Definitions.hex_b8.hex_8b.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Coefficients
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u
variable (p : ℕ) [Fact p.Prime]
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [Fact (‖(p : K)‖ < 1)]
  [IsDiscreteValuationRing (unitBall K)] [CharP (ResK K) p] [PerfectRing (ResK K) p]

theorem Reformulated.AutPerF.eq_algClToBdRPlus (s : AlgCl K →+* BdRPlus p (OCK K))
    (h₁ : ∀ x, BdRPlus.thetaC p (OCK K) (s x) = (x : CK K))
    (h₂ : ∀ a : KZero p K, s (algebraMap _ _ a) =
      algebraMap _ _ (AinfInv.liftFracWitt p (wittToOCK p K) a)) : s = algClToBdRPlus p K := by sorry
