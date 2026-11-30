-- Prove2me | Theorems.hex_6b.hex_2b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CuspFormFieldDegree_FormsRecord_mem_deepKRec
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord.mem_deepKRec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:38:46.168996+00:00
-- url     : https://prove2.me/theorems/6b2bd63c-ada1-5e29-a3ac-084aa4fda324
-- title:
--   Forms Record: mem deep KRec
-- statement:
--   The Forms Record construction uses the mem deep KRec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/CuspFormNormData.lean#L341-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/CuspFormNormData.lean#L341-L347

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open scoped TensorProduct ComplexOrder
attribute [instance] FormsRecord.acg FormsRecord.modK FormsRecord.fd FormsRecord.coefAcg FormsRecord.coefMod
open GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord
variable {D : D7} (Φ : FormsRecord D) {j : Lift D.R}

theorem GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord.mem_deepKRec (h : Φ.PositiveExponents) (G : ThetaWeight D j) (T : ℕ) (c : ℝ) (f : Φ.Cusp j G) :
    f ∈ Φ.deepKRec G T c ↔ ∀ (a : Φ.MaxCusp j) (χ : expGroup (Φ.geom a).X),
      (χ : Herm D.host (rho j)) ∈ shallowExponents D j T c (Φ.geom a).X → Φ.fjK a G χ f = 0 := by sorry
