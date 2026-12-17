-- Prove2me | Theorems.hex_72.hex_ca.Thm_GlobalTheory_MetFam_continuousAt_cHess_snd
-- name    : GlobalTheory.MetFam.continuousAt_cHess_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:22:36.410148+00:00
-- url     : https://prove2.me/theorems/72ca55d4-e7ee-5264-a635-a870f8cb9f7d
-- title:
--   Met Fam: continuous At c Hess snd
-- statement:
--   The Met Fam construction uses the continuous At c Hess snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernPartUniformBound.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernPartUniformBound.lean#L29-L39

import Mathlib
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_42.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartUniformBound
import Theorems.hex_e1.hex_f4.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_wd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped ComplexOrder
set_option autoImplicit false
open GlobalTheory GlobalTheory.MetFam
open MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb)
open scoped ContDiff ENNReal

theorem GlobalTheory.MetFam.continuousAt_cHess_snd {D : ℕ} {Θ : ℝ × V D → ℂ} {x₀ : ℝ × V D} (h : ContDiffAt ℝ 2 Θ x₀) :
    ContinuousAt (fun x : ℝ × V D => cHess D (fun v => Θ (x.1, v)) x.2) x₀ := by sorry
