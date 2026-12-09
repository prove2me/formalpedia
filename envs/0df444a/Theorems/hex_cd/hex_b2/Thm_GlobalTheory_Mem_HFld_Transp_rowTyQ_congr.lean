-- Prove2me | Theorems.hex_cd.hex_b2.Thm_GlobalTheory_Mem_HFld_Transp_rowTyQ_congr
-- name    : GlobalTheory.Mem.HFld.Transp.rowTyQ_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:26:46.770347+00:00
-- url     : https://prove2.me/theorems/cdb249dc-46c2-58ef-9c9a-61f4c567d7fb
-- title:
--   Transp: row Ty Q congr
-- statement:
--   The Transp construction uses the row Ty Q congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteAlgebraicSetHeckeFieldsSplit.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteAlgebraicSetHeckeFieldsSplit.lean#L28-L32

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_6a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameCfgRefl
import Definitions.hex_d6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsLiftsHeckeOperatorsCommute
import Definitions.hex_9f.hex_0e.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HeckeFieldSplit
import Definitions.hex_bd.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAlgebraicSetHeckeFieldsSplit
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

theorem GlobalTheory.Mem.HFld.Transp.rowTyQ_congr {X : Fields} (R : Ranks) {ξ ξ' : Chr X.F X.E X.K} (h : ξ = ξ')
    {Q Q' : Finset (HeightOneSpectrum (𝓞 X.E))} (Pp : Q) (hp : Pp.1 ∈ Q') :
    rowTyQ R ξ Q Pp = rowTyQ R ξ' Q' ⟨Pp.1, hp⟩ := by sorry
