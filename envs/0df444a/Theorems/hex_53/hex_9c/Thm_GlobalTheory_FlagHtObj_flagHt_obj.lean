-- Prove2me | Theorems.hex_53.hex_9c.Thm_GlobalTheory_FlagHtObj_flagHt_obj
-- name    : GlobalTheory.FlagHtObj.flagHt_obj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:25:58.312654+00:00
-- url     : https://prove2.me/theorems/539ce566-076f-5c0d-b295-a40a56029de2
-- title:
--   Flag Ht Obj: flag Ht obj
-- statement:
--   The Flag Ht Obj construction uses the flag Ht obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagHeightOfHh.lean#L52-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagHeightOfHh.lean#L52-L78

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_15.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineSelfIntersectionZeroOfEqualStatement
import Definitions.hex_54.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineIsNefOfAntitoneStatement
import Definitions.hex_5a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLineShiftCoordinateStatement
import Definitions.hex_e0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLinePermuteIndexStatement
import Definitions.hex_62.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoIntegralWeightsApproxRealStatement
import Definitions.hex_91.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationDerivativeVanishStatement
import Definitions.hex_cd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagHeightOfHh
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
open GlobalTheory GlobalTheory.FlagHtObj
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula Filter Topology

theorem GlobalTheory.FlagHtObj.flagHt_obj : Hypotheses2 → ∀ (ι : Type) [Fintype ι] (N : ℕ), GlobalTheory.FlagZ.HasHh ι N ∧ ∀ hh, GlobalTheory.FlagZ.IsHh ι N hh → FlagHt ι N hh := by sorry
