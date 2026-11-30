-- Prove2me | Theorems.hex_68.hex_c0.Thm_Formalism_L2_PairingIndexBounds_Ent_prod_span
-- name    : Formalism.L2.PairingIndexBounds.Ent.prod_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:29:19.50318+00:00
-- url     : https://prove2.me/theorems/68c06639-ed70-463c-9221-84489d654868
-- title:
--   Ent: prod span
-- statement:
--   The Ent construction uses the prod span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/InterpolationHolds.lean#L33-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/InterpolationHolds.lean#L33-L70

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent

theorem Formalism.L2.PairingIndexBounds.Ent.prod_span {ι R A : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing A] [Algebra R A] (S : ι → Set A)
    (T : Submodule R A) (h : ∀ f : ι → A, (∀ i, f i ∈ S i) → ∏ i, f i ∈ T) :
    ∀ f : ι → A, (∀ i, f i ∈ Submodule.span R (S i)) → ∏ i, f i ∈ T := by sorry
