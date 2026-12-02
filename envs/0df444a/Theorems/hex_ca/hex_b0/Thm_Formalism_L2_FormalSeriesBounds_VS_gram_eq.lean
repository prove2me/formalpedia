-- Prove2me | Theorems.hex_ca.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_VS_gram_eq
-- name    : Formalism.L2.FormalSeriesBounds.VS.gram_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:14:43.423236+00:00
-- url     : https://prove2.me/theorems/cab020fd-59bb-536d-8828-393a5d24b2d9
-- title:
--   VS: gram eq
-- statement:
--   The VS construction uses the gram eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsE.lean#L279-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsE.lean#L279-L311

import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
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

theorem Formalism.L2.FormalSeriesBounds.VS.gram_eq (o o' : Orb) (g g' : Fin 2) (μ : WVO (IS I0) → C) :
    ∑ col, lamG' Y p o col g * (lamG Y p o' col g' * (μ * ind (o', g'))) =
      if (o', g') = (o, 1 - g) then μ * ind (o', g') else 0 := by sorry
