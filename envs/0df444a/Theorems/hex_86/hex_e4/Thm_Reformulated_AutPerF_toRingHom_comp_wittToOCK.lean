-- Prove2me | Theorems.hex_86.hex_e4.Thm_Reformulated_AutPerF_toRingHom_comp_wittToOCK
-- name    : Reformulated.AutPerF.toRingHom_comp_wittToOCK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:11.229607+00:00
-- url     : https://prove2.me/theorems/86e44b53-7183-5db1-b84d-c3726632918a
-- title:
--   Aut Per F: to Ring Hom comp witt To OCK
-- statement:
--   The Aut Per F construction uses the to Ring Hom comp witt To OCK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/PadicField.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/PadicField.lean#L79-L81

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

theorem Reformulated.AutPerF.toRingHom_comp_wittToOCK (g : GalK K) :
    (MulSemiringAction.toRingHom (GalK K) (OCK K) g).comp (wittToOCK p K) = wittToOCK p K := by sorry
