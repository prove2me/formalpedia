-- Prove2me | Theorems.hex_91.hex_c1.Thm_GlobalTheory_ZarhinFam_AdjPf_mul_form_eq
-- name    : GlobalTheory.ZarhinFam.AdjPf.mul_form_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:06:27.09312+00:00
-- url     : https://prove2.me/theorems/91c1b564-e114-5ccb-a099-72409840c7c2
-- title:
--   Adj Pf: mul form eq
-- statement:
--   The Adj Pf construction uses the mul form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L80-L94

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_43.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderActionRosatiAdjoint
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.AdjPf
open Matrix

theorem GlobalTheory.ZarhinFam.AdjPf.mul_form_eq {d : ℕ} {N : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ} (hN : N ∈ ord d) :
    N * form d = fromBlocks (bA N + bC N * quat d) (bA N * (quat d)ᵀ + (d : ℤ) • bC N)
      ((d : ℤ) • bB d N + bE N * quat d) ((d : ℤ) • (bB d N * (quat d)ᵀ + bE N)) := by sorry
