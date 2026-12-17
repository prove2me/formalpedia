-- Prove2me | Theorems.hex_a4.hex_4b.Thm_GlobalTheory_FormalAlg_LiftRatios_mem_of_appLE_mem
-- name    : GlobalTheory.FormalAlg.LiftRatios.mem_of_appLE_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:48:44.304167+00:00
-- url     : https://prove2.me/theorems/a44bc955-8c22-56cd-9f08-2440d01a6c1e
-- title:
--   Lift Ratios: mem of app LE mem
-- statement:
--   The Lift Ratios construction uses the mem of app LE mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickeningTowerLiftedRatiosProjectiveRelations.lean#L36-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickeningTowerLiftedRatiosProjectiveRelations.lean#L36-L65

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_fb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerSquaresStatement
import Definitions.hex_ab.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeQuotientClosedImmersionIdealSheafStatement
import Definitions.hex_e0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLbOfGeneratedSystem
import Definitions.hex_bc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningTowerLiftedRatiosProjectiveRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalAlg GlobalTheory.FormalAlg.LiftRatios

theorem GlobalTheory.FormalAlg.LiftRatios.mem_of_appLE_mem (R : Type) [CommRing R] (I : Ideal R)
    (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
    (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left)
    (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) (e : ℕ)
    (V : (Y (e + 1)).left.Opens) (hV : IsAffineOpen V) (W : (Y e).left.Opens) (hW : β e ⁻¹ᵁ V = W)
    (x : Γ((Y (e + 1)).left, V)) (hx : ((β e).appLE V W hW.ge).hom x ∈ towerIdeal Y e I W) :
    x ∈ towerIdeal Y (e + 1) I V := by sorry
