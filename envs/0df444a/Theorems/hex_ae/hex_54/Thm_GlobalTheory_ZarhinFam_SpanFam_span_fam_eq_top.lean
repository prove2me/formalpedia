-- Prove2me | Theorems.hex_ae.hex_54.Thm_GlobalTheory_ZarhinFam_SpanFam_span_fam_eq_top
-- name    : GlobalTheory.ZarhinFam.SpanFam.span_fam_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:08:16.252646+00:00
-- url     : https://prove2.me/theorems/ae54e0c7-bc9b-59f7-b319-baa79406c6cf
-- title:
--   Span Fam: span fam eq top
-- statement:
--   The Span Fam construction uses the span fam eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinOrderSpanningFamilyPosDefMatrix.lean#L118-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinOrderSpanningFamilyPosDefMatrix.lean#L118-L130

import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Definitions.hex_d9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinOrderSpanningFamilyPosDefMatrix
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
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

theorem GlobalTheory.ZarhinFam.SpanFam.span_fam_eq_top {d : ℕ} : Submodule.span ℤ (Set.range (fam d)) = ⊤ := by sorry
