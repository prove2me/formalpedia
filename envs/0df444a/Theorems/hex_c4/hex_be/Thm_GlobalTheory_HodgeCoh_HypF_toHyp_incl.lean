-- Prove2me | Theorems.hex_c4.hex_be.Thm_GlobalTheory_HodgeCoh_HypF_toHyp_incl
-- name    : GlobalTheory.HodgeCoh.HypF.toHyp_incl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:38.497163+00:00
-- url     : https://prove2.me/theorems/c4be2eaf-928f-5c00-83d0-eb61525dcfe5
-- title:
--   Hyp F: to Hyp incl
-- statement:
--   The Hyp F construction uses the to Hyp incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PullTotMemBTot.lean#L148-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PullTotMemBTot.lean#L148-L150

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u v' u' v'' u''
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ CommAlgCat.{0} R)

theorem GlobalTheory.HodgeCoh.HypF.toHyp_incl {p p' : ℕ} (h : p ≤ p') (n : ℕ) (c : HypF F p' n) :
    HypF.toHyp F p n (HypF.incl F h n c) = HypF.toHyp F p' n c := by sorry
