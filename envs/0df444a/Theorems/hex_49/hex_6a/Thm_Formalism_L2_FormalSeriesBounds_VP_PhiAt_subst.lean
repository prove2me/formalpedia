-- Prove2me | Theorems.hex_49.hex_6a.Thm_Formalism_L2_FormalSeriesBounds_VP_PhiAt_subst
-- name    : Formalism.L2.FormalSeriesBounds.VP.PhiAt_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:24:30.578282+00:00
-- url     : https://prove2.me/theorems/496ac425-3a73-5fa2-8454-c4ef8128d740
-- title:
--   VP: Phi At subst
-- statement:
--   The VP construction uses the Phi At subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearCoeffExponentialEqIte.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearCoeffExponentialEqIte.lean#L57-L67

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
variable {ε : Pt C 1 dd} (hε : ∀ i, MvPowerSeries.constantCoeff (ε i) = 0)
include hε

theorem Formalism.L2.FormalSeriesBounds.VP.PhiAt_subst [Finite τ] {A : τ → MvPowerSeries τ' C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0)
    {u : Fin dd → MvPowerSeries τ C} (hu : ∀ i, MvPowerSeries.constantCoeff (u i) = 0) (m : Fin dd) :
    MvPowerSeries.subst A (PhiAt Y ε u m) = PhiAt Y ε (fun i => MvPowerSeries.subst A (u i)) m := by sorry
