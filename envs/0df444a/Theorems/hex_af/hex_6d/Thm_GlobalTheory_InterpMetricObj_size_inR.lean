-- Prove2me | Theorems.hex_af.hex_6d.Thm_GlobalTheory_InterpMetricObj_size_inR
-- name    : GlobalTheory.InterpMetricObj.size_inR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:27:02.311908+00:00
-- url     : https://prove2.me/theorems/af6d78d5-acf3-5e8e-9880-fc27ed48887d
-- title:
--   Interp Metric Obj: size in R
-- statement:
--   The Interp Metric Obj construction uses the size in R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSizeAndRangeBound.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSizeAndRangeBound.lean#L32-L49

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_62.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundaryStatement
import Definitions.hex_b0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicOffBoundaryStatement
import Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBoundStatement
import Definitions.hex_5c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialLogGrowthStatement
import Definitions.hex_20.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmoothStatement
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialVanishesFarStatement
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialApproximationStatement
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrectionStatement
import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.InterpMetricObj

theorem GlobalTheory.InterpMetricObj.size_inR : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c, (T.F c).Size ∧ (T.F c).InR O.Y.j := by sorry
