-- Prove2me | Theorems.hex_a0.hex_a1.Thm_GlobalTheory_TopLevelInv_det_mt_conj
-- name    : GlobalTheory.TopLevelInv.det_mt_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:44:47.312312+00:00
-- url     : https://prove2.me/theorems/a0a1006d-5001-5f3d-89f0-c4e390715ab1
-- title:
--   Top Level Inv: det mt conj
-- statement:
--   The Top Level Inv construction uses the det mt conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetUnitaryConjAtPlaceEqDetLatticeBasisComponent.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetUnitaryConjAtPlaceEqDetLatticeBasisComponent.lean#L28-L33

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_37.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMtCutPartCompl
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_92.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitaryConjAtPlaceEqDetLatticeBasisComponent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
open GlobalTheory GlobalTheory.TopLevelInv

theorem GlobalTheory.TopLevelInv.det_mt_conj {D : D7} (V : HSp D) (k u : GfC V) :
    (Formalism.L2.Theta.mt V ((u⁻¹ * k * u : GfC V) : GA D V)).det = (Formalism.L2.Theta.mt V (k : GA D V)).det := by sorry
