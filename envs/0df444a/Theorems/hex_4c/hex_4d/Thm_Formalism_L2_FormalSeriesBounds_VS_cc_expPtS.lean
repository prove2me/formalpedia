-- Prove2me | Theorems.hex_4c.hex_4d.Thm_Formalism_L2_FormalSeriesBounds_VS_cc_expPtS
-- name    : Formalism.L2.FormalSeriesBounds.VS.cc_expPtS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:59:10.010955+00:00
-- url     : https://prove2.me/theorems/4c4d4c72-a860-562e-bda3-8d4fdfce7cec
-- title:
--   VS: cc exp Pt S
-- statement:
--   The VS construction uses the cc exp Pt S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsU.lean#L331-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsU.lean#L331-L340

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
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
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))

theorem Formalism.L2.FormalSeriesBounds.VS.cc_expPtS (o : Orb) (g : Fin 2) (x : Fin 2 × Fin dd) :
    MvPowerSeries.constantCoeff ((Y.rawSelf (p o)).expPt g x) = 0 := by sorry
