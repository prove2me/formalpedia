-- Prove2me | Theorems.hex_b9.hex_8d.Thm_GlobalTheory_OrbDesc_orbK_eq_twOrbU
-- name    : GlobalTheory.OrbDesc.orbK_eq_twOrbU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:27.000412+00:00
-- url     : https://prove2.me/theorems/b98dabdc-4c33-54cf-801f-1c036ed118b3
-- title:
--   Orb Desc: orb K eq tw Orb U
-- statement:
--   The Orb Desc construction uses the orb K eq tw Orb U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbKEqZeroOfCusp.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbKEqZeroOfCusp.lean#L13-L29

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_cb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbUEqZeroOfCusp
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped Classical
open GlobalTheory GlobalTheory.OrbDesc

theorem GlobalTheory.OrbDesc.orbK_eq_twOrbU {G : Type} [Group G] (K0 : Subgroup G) (γ : G) (f : G → ℂ)
    (hbi : ∀ k ∈ K0, ∀ k' ∈ K0, ∀ g, f (k * g * k') = f g) :
    GlobalTheory.LKCount.orbK (MonoidHom.id G) K0 γ f =
      GlobalTheory.LKLoc.twOrbU (MonoidHom.id G) K0 γ (GlobalTheory.BCT.twCent (MonoidHom.id G) γ ⊓ K0) f := by sorry
