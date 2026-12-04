-- Prove2me | Theorems.hex_96.hex_27.Thm_Formalism_L2_DIV_DivisionPackageColumns_linkRec
-- name    : Formalism.L2.DIV.DivisionPackageColumns.linkRec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:18.441191+00:00
-- url     : https://prove2.me/theorems/96279050-cc63-5e1e-b7f7-39e71e735a74
-- title:
--   Division Package Columns: link Rec
-- statement:
--   The Division Package Columns construction uses the link Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean#L146-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean#L146-L166

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
variable {D : D7}
attribute [instance] DivisionRowsColumns.grp DivisionRowsColumns.fin

theorem Formalism.L2.DIV.DivisionPackageColumns.linkRec {L : SizeData₂ D} {Rt : DivisionRowsColumns L} {C Cabs : ℝ} (P : DivisionPackageColumns Rt C Cabs)
    (h2 : Formalism.MainNotions.LocalQuadraticParts.adm2 D L) (hcut : ∀ μ, Formalism.BasicNotions.DV.Used D μ → Formalism.L2.G.ServJoint.CutUp D μ)
    (hN : Formalism.BasicNotions.DV.NprimeDef D L) (u : D.what₂.Word) :
    DivClausesR P.Pk.core (P.R u) (P.wU u) (P.Nu u) (sgRec L u) ∧
      (∀ y : Fin ((P.inp u).ch.c 0) → D.what₂.LL,
        (P.hQ u).coL ((chainMat (P.inp u).ch.Kj ⟨(Rt.c.memQ (P.wU u)).n + 1, by have := (P.hQ u).hmm; omega⟩).mulVec y) =
          Formalism.L2.Ker.colMu Rt.c.W Rt.c.Ch Rt.c.sel (Rt.c.mu Rt.A3.fam3.base3.μ0) (Rt.c.cst Rt.A3.fam3.base3.μ0) (Rt.c.Li Rt.A3.fam3.base3.μ0)
            Rt.c.Am (Rt.c.wd (P.wU u)) Rt.c.m2 (Rt.c.b Rt.A3.fam3.base3.μ0 (P.wU u)) (Rt.c.hY Rt.A3.fam3.base3.μ0 (P.wU u)) Rt.c.Lv
            (Rt.c.hK Rt.A3.fam3.base3.μ0 (P.wU u)) (Rt.c.hF Rt.A3.fam3.base3.μ0 (P.wU u)) (Rt.c.hL Rt.A3.fam3.base3.μ0)
            (colOfCoord Rt.c.W Rt.c.Ch Rt.c.hX (Rt.c.wd (P.wU u)) fun i => y (Fin.cast (P.inp u).ch.c0.symm i))) ∧
      ∀ (φ : Fin (ramDim Rt.c.W Rt.c.Ch Rt.c.hX (Rt.c.wd (P.wU u))) → D.what₂.LL)
        (F : Fin ((Rt.A3.side3 Rt.P1 Rt.ψ1 P.Pk.Zs).nV Rt.A3.fam3.base3.μ0) → D.what₂.LL),
        (P.inp u).ch.PtL ((chainMat (P.inp u).ch.Kj (Fin.last (P.inp u).ch.mm)).mulVec fun i => φ (Fin.cast (P.inp u).ch.c0 i)) F =
          colPerL (Rt.c.hP Rt.A3.fam3.base3.μ0) Rt.c.Xg (Rt.c.wd (P.wU u)) (Rt.c.ev P.Pk.Zs Rt.A3.fam3.base3.μ0)
            (Formalism.L2.Ker.colMu Rt.c.W Rt.c.Ch Rt.c.sel (Rt.c.mu Rt.A3.fam3.base3.μ0) (Rt.c.cst Rt.A3.fam3.base3.μ0) (Rt.c.Li Rt.A3.fam3.base3.μ0)
              Rt.c.Am (Rt.c.wd (P.wU u)) Rt.c.m2 (Rt.c.b Rt.A3.fam3.base3.μ0 (P.wU u)) (Rt.c.hY Rt.A3.fam3.base3.μ0 (P.wU u)) Rt.c.Lv
              (Rt.c.hK Rt.A3.fam3.base3.μ0 (P.wU u)) (Rt.c.hF Rt.A3.fam3.base3.μ0 (P.wU u)) (Rt.c.hL Rt.A3.fam3.base3.μ0)
              (colOfCoord Rt.c.W Rt.c.Ch Rt.c.hX (Rt.c.wd (P.wU u)) φ)) F := by sorry
