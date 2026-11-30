-- Prove2me | Theorems.hex_bd.hex_34.Thm_Formalism_MainNotions_G_LatticeSystems_ch_chain
-- name    : Formalism.MainNotions.G.LatticeSystems.ch_chain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:35.356112+00:00
-- url     : https://prove2.me/theorems/bd3497fd-39e7-5b64-a9ac-83269fa75d71
-- title:
--   Lattice Systems: ch chain
-- statement:
--   The Lattice Systems construction uses the ch chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L805-L821
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L805-L821

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.ch_chain (G : GAtP p) (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ)
    (h : ∀ v ∈ VV, RestLocChain G v (t v)) :
    (∀ σ, ∀ v ∈ VV, latSys G t (Function.update σ v Slot.base) ≤ latSys G t (Function.update σ v Slot.ball)) ∧
    (∀ σ, ∀ v ∈ VV, latSys G t (Function.update σ v Slot.dual) ≤ latSys G t (Function.update σ v Slot.base)) ∧
    (∀ σ, ∀ v ∈ VV, ∀ x ∈ latSys G t (Function.update σ v Slot.ball),
      G.P.w ^ t v • x ∈ latSys G t (Function.update σ v Slot.base)) ∧
    (∀ σ, ∀ v ∈ VV, ∀ x ∈ latSys G t (Function.update σ v Slot.base),
      G.P.w ^ t v • x ∈ latSys G t (Function.update σ v Slot.dual)) := by sorry
