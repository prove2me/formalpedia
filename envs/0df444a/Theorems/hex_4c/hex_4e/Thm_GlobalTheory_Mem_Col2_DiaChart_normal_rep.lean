-- Prove2me | Theorems.hex_4c.hex_4e.Thm_GlobalTheory_Mem_Col2_DiaChart_normal_rep
-- name    : GlobalTheory.Mem.Col2.DiaChart.normal_rep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:35:09.761019+00:00
-- url     : https://prove2.me/theorems/4c4e9507-6122-59f4-9df4-e42e30f69329
-- title:
--   Dia Chart: normal rep
-- statement:
--   The Dia Chart construction uses the normal rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondOperatorsOnCharts.lean#L19-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondOperatorsOnCharts.lean#L19-L40

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_43.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMulStatement
import Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetFramesInvariantRationalUnitaryStatement
import Definitions.hex_28.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfLastCoordinateDilationOnePrimeStatement
import Definitions.hex_98.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRowStatement
import Definitions.hex_36.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorsOnCharts
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DiaChart

theorem GlobalTheory.Mem.Col2.DiaChart.normal_rep {G D A : Type} [Group G] [MulAction G D] (f : D → A) (pref : D → Prop)
    (h : ∀ q, pref q ↔ f q = Classical.epsilon (p := fun r => ∃ g : G, r = f (g • q)) (h := ⟨f q⟩))
    (d d' : D) (hd : ∀ g : G, f (g • d') = f (g • d)) :
    f (prefRep pref (Quotient.mk (MulAction.orbitRel G D) d')) = f (prefRep pref (Quotient.mk (MulAction.orbitRel G D) d)) := by sorry
