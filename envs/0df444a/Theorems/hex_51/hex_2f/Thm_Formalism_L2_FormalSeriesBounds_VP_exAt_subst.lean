-- Prove2me | Theorems.hex_51.hex_2f.Thm_Formalism_L2_FormalSeriesBounds_VP_exAt_subst
-- name    : Formalism.L2.FormalSeriesBounds.VP.exAt_subst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:36:40.661171+00:00
-- url     : https://prove2.me/theorems/512f805f-197f-5efa-bf6c-220a1398b50b
-- title:
--   VP: ex At subst
-- statement:
--   The VP construction uses the ex At subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearCoeffExponentialEqIte.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearCoeffExponentialEqIte.lean#L50-L52

import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)

theorem Formalism.L2.FormalSeriesBounds.VP.exAt_subst [Finite τ] {A : τ → MvPowerSeries τ' C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0)
    {u : Fin dd → MvPowerSeries τ C} (hu : ∀ i, MvPowerSeries.constantCoeff (u i) = 0) (i : Fin dd) :
    MvPowerSeries.subst A (exAt Y u i) = exAt Y (fun i => MvPowerSeries.subst A (u i)) i := by sorry
