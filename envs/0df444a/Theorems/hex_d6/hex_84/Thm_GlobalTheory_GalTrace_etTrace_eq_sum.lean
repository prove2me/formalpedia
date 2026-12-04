-- Prove2me | Theorems.hex_d6.hex_84.Thm_GlobalTheory_GalTrace_etTrace_eq_sum
-- name    : GlobalTheory.GalTrace.etTrace_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:57:04.946326+00:00
-- url     : https://prove2.me/theorems/d68473c5-9c5c-5691-becb-820ddb1c79c4
-- title:
--   Gal Trace: et Trace eq sum
-- statement:
--   The Gal Trace construction uses the et Trace eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgePullHodgeTraceHodgePull.lean#L15-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgePullHodgeTraceHodgePull.lean#L15-L55

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_98.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgeTraceHodgePull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
open Opposite TensorProduct Limits GlobalTheory.Points
noncomputable section
open GlobalTheory GlobalTheory.GalTrace

theorem GlobalTheory.GalTrace.etTrace_eq_sum {B B' K : Type} [CommRing B] [CommRing B'] [Algebra B B'] [Module.Finite B B']
    [Algebra.Etale B B'] [Field K] [IsAlgClosed K] [Algebra B K] {ι : Type} (R : Finset ι)
    (τ : ι → (B' →ₐ[B] K)) (hinj : Set.InjOn τ R) (hsurj : ∀ t : B' →ₐ[B] K, ∃ r ∈ R, τ r = t)
    (b : B') : algebraMap B K (etTrace B B' b) = ∑ r ∈ R, τ r b := by sorry
