-- Prove2me | Theorems.hex_aa.hex_6d.Thm_Formalism_ExponentWindows_E_LC_NN_dvd_lamLess
-- name    : Formalism.ExponentWindows.E.LC.NN_dvd_lamLess
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:06:30.693457+00:00
-- url     : https://prove2.me/theorems/aa6d82a9-9768-4305-b50b-f63d35a24b45
-- title:
--   LC: NN dvd lam Less
-- statement:
--   The LC construction uses the NN dvd lam Less property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L172-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L172-L186

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {r : ℕ}

theorem Formalism.ExponentWindows.E.LC.NN_dvd_lamLess (ϖ : O) (hϖ : Irreducible ϖ) {ℓ ell : ℕ} {p : ℕ → PowerSeries O}
    (hp : DistinguishedFamily ϖ ℓ ell p) (H b : ℕ → ℕ) (kind : ℕ → Kind) (V : ℕ → Submodule O (Fin r → O))
    (y : Fin r → PowerSeries O) (hy : NN ϖ p H b kind V ell y) (s₁ : ℕ) (hs₁ : s₁ < ell)
    (honly : ∀ s < ell, s ≠ s₁ → kind s ≠ Kind.up) (g : (Fin r → O) →ₗ[O] O) :
    LamLess p H ell s₁ (b s₁) ∣ linExt g y := by sorry
