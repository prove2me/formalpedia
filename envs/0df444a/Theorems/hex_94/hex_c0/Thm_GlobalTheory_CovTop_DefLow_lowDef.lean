-- Prove2me | Theorems.hex_94.hex_c0.Thm_GlobalTheory_CovTop_DefLow_lowDef
-- name    : GlobalTheory.CovTop.DefLow.lowDef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:46:51.689528+00:00
-- url     : https://prove2.me/theorems/94c05998-66d2-525b-a6eb-871c2a5e5681
-- title:
--   Def Low: low Def
-- statement:
--   The Def Low construction uses the low Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowDefinitionFromAnchor.lean#L21-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowDefinitionFromAnchor.lean#L21-L50

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_8a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuLowerBoundLastIndexStatement
import Definitions.hex_7e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoDefiniteBoundGeAnchoredMainTermSubCrudeErrorsStatement
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDimensionLogBoundStatement
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Definitions.hex_d9.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDefinitionFromAnchor
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.DefPt GlobalTheory.FlatLine
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.DefLow

theorem GlobalTheory.CovTop.DefLow.lowDef : Hypotheses2 → Gram → Anchor → LowDef := by sorry
