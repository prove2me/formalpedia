-- Prove2me | Theorems.hex_bc.hex_32.Thm_GlobalTheory_SiegLoc_siegAt_of_siegelToroidalIntegral
-- name    : GlobalTheory.SiegLoc.siegAt_of_siegelToroidalIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:33:38.661213+00:00
-- url     : https://prove2.me/theorems/bc329b34-7945-5751-aade-da45378c5830
-- title:
--   Sieg Loc: sieg At of siegel Toroidal Integral
-- statement:
--   The Sieg Loc construction uses the sieg At of siegel Toroidal Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelAtOfKnownTheorem.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelAtOfKnownTheorem.lean#L25-L27

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Definitions.hex_82.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelAtOfKnownTheorem
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegLoc

theorem GlobalTheory.SiegLoc.siegAt_of_siegelToroidalIntegral (h : GlobalTheory.Published.SiegelToroidalIntegral) (g : ℕ) (hg : 1 ≤ g) :
    ∃ φ : InvFun ℤ, IsPolFan id g φ ∧ ∀ n : ℕ, 3 ≤ n → Odd n → SiegAt g φ n := by sorry
