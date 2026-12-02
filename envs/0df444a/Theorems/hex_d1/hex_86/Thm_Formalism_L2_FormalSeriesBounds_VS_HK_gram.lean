-- Prove2me | Theorems.hex_d1.hex_86.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_gram
-- name    : Formalism.L2.FormalSeriesBounds.VS.HK_gram
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:14:42.74167+00:00
-- url     : https://prove2.me/theorems/d186587d-f5f8-5db8-b531-65037fa38f31
-- title:
--   VS: HK gram
-- statement:
--   The VS construction uses the HK gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsU.lean#L165-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsU.lean#L165-L170

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs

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
variable {Y p} {γ γ' : Orb → Fin 2 → Fin 2 → Pt C 1 dd} (hs : SelfSep Y p) (hG : ∀ o, GmPack Y (p o) (γ o) (γ' o))
include hs hG

theorem Formalism.L2.FormalSeriesBounds.VS.HK_gram (o o' : Orb) (g g' : Fin 2) {μ : WVO (IS I0) → C} (hμ : GK Y p (μ * ind (o', g'))) :
    Cg V (AA Y p) (∑ col, HK Y p (lamG Y p o col g * ind (o, g)) (lamG Y p o' col g' * (μ * ind (o', g'))))
      (HK Y p (ind (o, g)) (if (o', g') = (o, 1 - g) then μ * ind (o', g') else 0)) := by sorry
