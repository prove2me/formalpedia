-- Prove2me | Theorems.hex_91.hex_83.Thm_P2M_GlobalTheory_FlatPlaceLoc_suppAt_mul__f289c4ae2e89
-- name    : P2M_GlobalTheory_FlatPlaceLoc_suppAt_mul__f289c4ae2e89
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:17:03.935256+00:00
-- url     : https://prove2.me/theorems/9183e727-af1e-5177-b6ed-384946fb37fb
-- title:
--   P2 M Global Theory Flat Place Loc supp At mul  f289c4ae2e89: P2 M Global Theory Flat Place Loc supp At mul  f289c4ae2e89
-- statement:
--   The P2 M Global Theory Flat Place Loc supp At mul  f289c4ae2e89 construction uses the P2 M Global Theory Flat Place Loc supp At mul  f289c4ae2e89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DictionaryPointsLocalMatricesLargeDepth.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DictionaryPointsLocalMatricesLargeDepth.lean#L46-L50

import Mathlib
import Definitions.hex_a8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsVEqOne
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalLatticeEqIffIdempotentComponentsOver
import Definitions.hex_91.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitFrameGLFiniteMatrixOffPlaceEqOne
import Definitions.hex_7a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DictionaryPointsLocalMatricesLargeDepth
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlatPlace GlobalTheory.LocMod GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.FlatPlaceLoc
open GlobalTheory.FlatPlace GlobalTheory.LocMod
variable {D : D7}

theorem P2M_GlobalTheory_FlatPlaceLoc_suppAt_mul__f289c4ae2e89 {e : AE D} {V : HSp D} {a b : GA D V} (ha : SuppAt e V a) (hb : SuppAt e V b) : SuppAt e V (a * b) := by sorry

alias «GlobalTheory».«FlatPlaceLoc».«suppAt_mul'» := P2M_GlobalTheory_FlatPlaceLoc_suppAt_mul__f289c4ae2e89
