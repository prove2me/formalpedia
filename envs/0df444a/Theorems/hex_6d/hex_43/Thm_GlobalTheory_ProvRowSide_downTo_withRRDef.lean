-- Prove2me | Theorems.hex_6d.hex_43.Thm_GlobalTheory_ProvRowSide_downTo_withRRDef
-- name    : GlobalTheory.ProvRowSide.downTo_withRRDef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:26:18.936749+00:00
-- url     : https://prove2.me/theorems/6d4304e9-7582-593b-9c6a-8a63b85699ee
-- title:
--   Prov Row Side: down To with RRDef
-- statement:
--   The Prov Row Side construction uses the down To with RRDef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordMapBasisFun.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordMapBasisFun.lean#L79-L84

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField
open GlobalTheory GlobalTheory.ProvRowSide
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]

theorem GlobalTheory.ProvRowSide.downTo_withRRDef (S : RowSide D EE) (μ : D.what₂.Tup) :
    ∀ j, (withRRDef S).downTo μ j = S.downTo μ j
  := by sorry
