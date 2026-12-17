-- Prove2me | Theorems.hex_75.hex_88.Thm_GlobalTheory_ShFam_pn_metsOf_none
-- name    : GlobalTheory.ShFam.pn_metsOf_none
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:51:18.507633+00:00
-- url     : https://prove2.me/theorems/75884318-1b36-58cd-97c5-4e485e85a2f0
-- title:
--   Sh Fam: pn mets Of none
-- statement:
--   The Sh Fam construction uses the pn mets Of none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIsHodgeFrameIff.lean#L200-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIsHodgeFrameIff.lean#L200-L207

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HodgeGramEqRiemann
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.TrueGeo GlobalTheory.TrueCx
open scoped ContDiff
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
variable (x : ToroidalCompactificationData s) (Φ : s.Flag)
variable (k : s.Comp) (R : Option ℝ) (σ : D.what₂.LL →+* ℂ) (n n' : Letter S.Dw → ℤ)
variable {x Φ k σ n} {p : Pts (Φ.C k).Y σ}

theorem GlobalTheory.ShFam.pn_metsOf_none {g : (Φ.C k).FrameAt p} (hg : IsHodgeFrame s.U _ g) {f : (Φ.C k).Y.Fn} {a : ℂ}
    (h : IsCoord (Φ.C k) p.1 g n f a) :
    (cxSt D.what₂.LL).pn _ σ _ (metsOf x Φ k none σ n) ((cxSt D.what₂.LL).cx _ σ f) p =
      ‖a‖ ^ 2 * ∏ z : Letter S.Dw, (2 * Real.pi * xiR D) ^ n z := by sorry
