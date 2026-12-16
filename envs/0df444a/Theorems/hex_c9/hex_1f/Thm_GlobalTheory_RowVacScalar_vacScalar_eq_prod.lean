-- Prove2me | Theorems.hex_c9.hex_1f.Thm_GlobalTheory_RowVacScalar_vacScalar_eq_prod
-- name    : GlobalTheory.RowVacScalar.vacScalar_eq_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T21:16:11.195109+00:00
-- url     : https://prove2.me/theorems/c91f894c-9142-5368-adea-d076b322f346
-- title:
--   Row Vac Scalar: vac Scalar eq prod
-- statement:
--   The Row Vac Scalar construction uses the vac Scalar eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridStandardVacuumScalarEqProdLocalPlaces.lean#L63-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridStandardVacuumScalarEqProdLocalPlaces.lean#L63-L90

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetIdlVal
import Definitions.hex_68.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumEqProdSplitPlaceFactorsStatement
import Definitions.hex_49.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VecOfEqIntertwiner
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_05.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatNotSelfDual
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_bc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDataLines
import Definitions.hex_6a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridStandardVacuumScalarEqProdLocalPlaces
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv GlobalTheory.SplitFlip
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.RowVacScalar
noncomputable section

theorem GlobalTheory.RowVacScalar.vacScalar_eq_prod : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
    (S : GridChoice W U) {μ₀ : T}, L.Is μ₀ → ∀ (t : T) (i : ℕ), i + 1 ≤ D.R.m →
    ∀ q : GA D (G.pS (.chi i D.R.m)) × GA D (G.pT (.chi i D.R.m)), q.1 ∈ GfC (G.pS (.chi i D.R.m)) → q.2 ∈ GfC (G.pT (.chi i D.R.m)) →
    (∀ y, y ∈ latHat D.host.F D.host.E (S.N.latS (.chi i D.R.m) : Set (Fin (G.pS (.chi i D.R.m)).rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt _ q.1).map (finPart D)).mulVec y ∈
        latHat D.host.F D.host.E (S.N.latS (.chi i D.R.m) : Set (Fin (G.pS (.chi i D.R.m)).rank → D.host.E))) →
    (∀ y, y ∈ latHat D.host.F D.host.E (S.N.latT (.chi i D.R.m) : Set (Fin (G.pT (.chi i D.R.m)).rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt _ q.2).map (finPart D)).mulVec y ∈
        latHat D.host.F D.host.E (S.N.latT (.chi i D.R.m) : Set (Fin (G.pT (.chi i D.R.m)).rank → D.host.E))) →
    ∀ c : ℂ, W.om (.chi i D.R.m) q (S.Z.vac (.chi i D.R.m)) = c • S.Z.vac (.chi i D.R.m) →
    c = ∏ w : locPl G t, GlobalTheory.RowVacScalar.splitScal G (.chi i D.R.m) w.1 q.1 q.2 := by sorry
