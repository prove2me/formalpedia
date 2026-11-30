-- Prove2me | Theorems.hex_db.hex_10.Thm_UpperTheory_ringKrullDim_mvPowerSeries_fin_field
-- name    : UpperTheory.ringKrullDim_mvPowerSeries_fin_field
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:15.464048+00:00
-- url     : https://prove2.me/theorems/db10a80b-6d75-4d54-9b9f-7e56973d5c7f
-- title:
--   Upper Theory: ring Krull Dim mv Power Series fin field
-- statement:
--   The Upper Theory construction uses the ring Krull Dim mv Power Series fin field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/RingKrullDimMvPowerSeriesFinField.lean#L37-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/RingKrullDimMvPowerSeriesFinField.lean#L37-L89

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_b2.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PiSpanVariable
import Definitions.hex_48.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RingKrullDimMvPowerSeriesFinField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg

theorem UpperTheory.ringKrullDim_mvPowerSeries_fin_field :
    ∀ (O E : Type) [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E] (S : Type) [CommRing S] [Algebra O S] [IsNoetherianRing S] (x : S →ₐ[O] O) (n : ℕ) (φ : S →ₐ[O] MvPowerSeries (Fin n) E) (t : Fin n → S) (c : O), c ≠ 0 → (∀ a, MvPowerSeries.constantCoeff (φ a) = algebraMap O E (x a)) → (∀ i, φ (t i) - c • MvPowerSeries.X i ∈ maximalIdeal (MvPowerSeries (Fin n) E) ^ 2) → (n : ℕ∞) ≤ (RingHom.ker x).height := by sorry
