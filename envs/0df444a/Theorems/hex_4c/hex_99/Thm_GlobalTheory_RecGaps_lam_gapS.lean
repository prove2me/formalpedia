-- Prove2me | Theorems.hex_4c.hex_99.Thm_GlobalTheory_RecGaps_lam_gapS
-- name    : GlobalTheory.RecGaps.lam_gapS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:14:20.46214+00:00
-- url     : https://prove2.me/theorems/4c99756e-06a9-5bd7-a9f2-ee7db273acbe
-- title:
--   Rec Gaps: lam gap S
-- statement:
--   The Rec Gaps construction uses the lam gap S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnchoredWeightIndefiniteLiftGaps.lean#L52-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnchoredWeightIndefiniteLiftGaps.lean#L52-L76

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ComponentModelWeightDimensionDictionary
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_50.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnchoredWeightIndefiniteLiftGaps
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
  GlobalTheory.CompHS GlobalTheory.HSApp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RecGaps
open Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.NTheta
variable {R : Ranks}

theorem GlobalTheory.RecGaps.lam_gapS {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (t : D.what₂.Tau) (n : ℕ) (hn : n + 1 < D.R.r) :
    LevelStarExponents.gapS D P.Cgap < ((lamAt (D.hc t) n - lamAt (D.hc t) (n + 1) : ℚ) : ℝ) := by sorry
