-- Prove2me | Theorems.hex_53.hex_2a.Thm_Formalism_ZetaNonvanishing_EisensteinGaussValuationBounds_cvr_step
-- name    : Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds.cvr_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:46:38.111509+00:00
-- url     : https://prove2.me/theorems/532a1436-655f-4945-a81a-97a55919383c
-- title:
--   Eisenstein Gauss Valuation Bounds: cvr step
-- statement:
--   The Eisenstein Gauss Valuation Bounds construction uses the cvr step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/LemmaCRam.lean#L43-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/LemmaCRam.lean#L43-L121

import Definitions.hex_89.hex_a5.Def_Formalism_EisensteinCokernelLengths_RationalTailBound
import Definitions.hex_74.hex_3f.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_GaussRam
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f8.hex_df.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LemmaCRam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
open scoped ENNReal
open Formalism.NOK
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds.cvr_step {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ} (he : 1 ≤ e) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (E : ℕ → Polynomial O) (u : ℕ → PowerSeries O)
    (hEis : ∀ s, EisE ϖ e (E s) (ℓ ^ s))
    (hu : ∀ s, IsUnit (u s)) {ell g a b₀ b₁ s₀ s₁ k : ℕ} (hs : s₀ < s₁)
    (hmem : PowerSeries.C (ϖ ^ a) *
        (∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g) ^ 2 *
        (u s₀ * (E s₀ : PowerSeries O)) ^ b₀ ∈
      Ideal.span {PowerSeries.C (ϖ ^ k), (u s₁ * (E s₁ : PowerSeries O)) ^ b₁})
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ e)
    (hlt : (a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ < b₁ * τ) :
    (k : ℝ) ≤ (a : ℝ) + 2 * e * g * ell + b₀ / ℓ * τ := by sorry
