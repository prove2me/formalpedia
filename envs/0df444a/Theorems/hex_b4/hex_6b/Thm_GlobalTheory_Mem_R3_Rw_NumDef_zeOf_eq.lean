-- Prove2me | Theorems.hex_b4.hex_6b.Thm_GlobalTheory_Mem_R3_Rw_NumDef_zeOf_eq
-- name    : GlobalTheory.Mem.R3.Rw.NumDef.zeOf_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:02:12.2289+00:00
-- url     : https://prove2.me/theorems/b46bb128-871c-5f12-9455-60c2b5afba4d
-- title:
--   Num Def: ze Of eq
-- statement:
--   The Num Def construction uses the ze Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodFactorisationScalarReferenceTupleEqOne.lean#L290-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodFactorisationScalarReferenceTupleEqOne.lean#L290-L306

import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFactorisationScalarReferenceTupleEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.NumDef

theorem GlobalTheory.Mem.R3.Rw.NumDef.zeOf_eq {R : Ranks} (Dd : Rows.Data R) (u : Dd.Word) (μ : Dd.Tup) (c : ℂ)
    (h : ZeFact Dd u μ c) (hc : ∃ z : Dd.LL, Dd.embLL z = c) :
    Dd.embLL (zeVal Dd u μ : Dd.LL) = c := by sorry
