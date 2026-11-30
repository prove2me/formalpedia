-- Prove2me | Theorems.hex_65.hex_bd.Thm_Formalism_ExponentWindows_E_LC_NN_dvd_lam
-- name    : Formalism.ExponentWindows.E.LC.NN_dvd_lam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:06:17.397064+00:00
-- url     : https://prove2.me/theorems/65bd179e-4bf5-4efa-8333-6f36d2a84a2f
-- title:
--   LC: NN dvd lam
-- statement:
--   The LC construction uses the NN dvd lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L188-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L188-L199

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

theorem Formalism.ExponentWindows.E.LC.NN_dvd_lam (ϖ : O) (hϖ : Irreducible ϖ) {ℓ ell : ℕ} {p : ℕ → PowerSeries O}
    (hp : DistinguishedFamily ϖ ℓ ell p) (H b : ℕ → ℕ) (kind : ℕ → Kind) (V : ℕ → Submodule O (Fin r → O))
    (y : Fin r → PowerSeries O) (hy : NN ϖ p H b kind V ell y) (s₁ : ℕ)
    (honly : ∀ s < ell, s ≠ s₁ → kind s ≠ Kind.up) (g : (Fin r → O) →ₗ[O] O)
    (hg : ∀ v ∈ V s₁, g v = 0) : abelian₂ p H ell ∣ linExt g y := by sorry
