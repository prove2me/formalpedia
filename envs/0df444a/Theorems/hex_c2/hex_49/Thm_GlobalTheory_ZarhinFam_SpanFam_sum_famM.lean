-- Prove2me | Theorems.hex_c2.hex_49.Thm_GlobalTheory_ZarhinFam_SpanFam_sum_famM
-- name    : GlobalTheory.ZarhinFam.SpanFam.sum_famM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:18:58.297013+00:00
-- url     : https://prove2.me/theorems/c2495bc6-dccd-584f-968d-32cc95f35b72
-- title:
--   Span Fam: sum fam M
-- statement:
--   The Span Fam construction uses the sum fam M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinOrderSpanningFamilyPosDefMatrix.lean#L76-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinOrderSpanningFamilyPosDefMatrix.lean#L76-L93

import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Definitions.hex_d9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinOrderSpanningFamilyPosDefMatrix
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.SpanFam

theorem GlobalTheory.ZarhinFam.SpanFam.sum_famM {d : ℕ} (hd : 0 < d) :
    ∑ t, famM d t * form d * (famM d t)ᵀ = ((8 * d : ℕ) : ℤ) • form d := by sorry
