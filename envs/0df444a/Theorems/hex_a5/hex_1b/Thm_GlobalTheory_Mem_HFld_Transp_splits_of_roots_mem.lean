-- Prove2me | Theorems.hex_a5.hex_1b.Thm_GlobalTheory_Mem_HFld_Transp_splits_of_roots_mem
-- name    : GlobalTheory.Mem.HFld.Transp.splits_of_roots_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:27:04.175921+00:00
-- url     : https://prove2.me/theorems/a51b2495-3253-5a8a-86fd-020758710ac0
-- title:
--   Transp: splits of roots mem
-- statement:
--   The Transp construction uses the splits of roots mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteAlgebraicSetHeckeFieldsSplit.lean#L147-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteAlgebraicSetHeckeFieldsSplit.lean#L147-L155

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_6a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameCfgRefl
import Definitions.hex_d6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsLiftsHeckeOperatorsCommute
import Definitions.hex_9f.hex_0e.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HeckeFieldSplit
import Definitions.hex_bd.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAlgebraicSetHeckeFieldsSplit
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HFld GlobalTheory.Mem.HFld.Transp
open Formalism.L2.Col Polynomial

theorem GlobalTheory.Mem.HFld.Transp.splits_of_roots_mem {K L : Type} [Field K] [Field L] (σ0 : K →+* ℂ) (σ : L →+* ℂ) (ι : K →+* L)
    (hι : σ.comp ι = σ0) (p : K[X]) (hr : ∀ z ∈ (p.map σ0).roots, ∃ y, σ y = z) : (p.map ι).Splits := by sorry
