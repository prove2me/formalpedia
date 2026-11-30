-- Prove2me | Theorems.hex_52.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_VP_pullS_exp
-- name    : Formalism.L2.FormalSeriesBounds.VP.pullS_exp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:51:48.387048+00:00
-- url     : https://prove2.me/theorems/52bf82c0-4e07-4c04-9845-4517c18e23e3
-- title:
--   VP: pull S exp
-- statement:
--   The VP construction uses the pull S exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ValuationEqSelfOfUnitGerm.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ValuationEqSelfOfUnitGerm.lean#L36-L53

import Definitions.hex_fe.hex_0e.Def_Formalism_LocalToGlobal_CharacterGerms_GermLiftSelfSt
import Definitions.hex_1a.hex_e2.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqSelfOfUnitGerm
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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
open Formalism.L2.FormalSeriesBounds.VP
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))

theorem Formalism.L2.FormalSeriesBounds.VP.pullS_exp {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n) (E : PS C 1 dd) (hE : MvPowerSeries.constantCoeff E = 1) :
    pullS Y p pl (∏ b : Fin n, ev (n := n) ![pt C dd b] E) =
      ∏ ρ : Fin N, rowOf ρ (pull2 Y p (∏ col : Fin 2, ev (n := 2) ![pt C dd col] E)) := by sorry
