-- Prove2me | Theorems.hex_b7.hex_89.Thm_GlobalTheory_Mem_R3_RowsRead_exists_matEq_ptE
-- name    : GlobalTheory.Mem.R3.RowsRead.exists_matEq_ptE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:46:03.469221+00:00
-- url     : https://prove2.me/theorems/b7891dc6-b3c6-50ba-a27e-c57fb59ec0c1
-- title:
--   Rows Read: exists mat Eq pt E
-- statement:
--   The Rows Read construction uses the exists mat Eq pt E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRowFormsAdelicDecoratedLattices.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRowFormsAdelicDecoratedLattices.lean#L31-L40

import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_7f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStdWtCast
import Definitions.hex_2b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormsFiniteGroupActionEqFlagLevelRightTranslaStatement
import Definitions.hex_1c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitHeckeRowsEqDoubleCosetOperatorsStatement
import Definitions.hex_5c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjHeckeFamIApply
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_bc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowFormsAdelicDecoratedLattices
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowsRead

theorem GlobalTheory.Mem.R3.RowsRead.exists_matEq_ptE (X : Stages) {px : PreX X.B.toPre} (I : Col2.ColIn X.B px) (hI : I.Ok) {U : Set I.ι}
    (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (hβ : L.βX = 1) :
    ∃ hc : CMData X.B.fields.F X.B.fields.E, ∀ h : Bridge.Gf X.toD7.sp.X', ∃ x : Formalism.L2.Col.UAd hc (X.B.R.N X.B.R.m - 1),
      MatEq (matIn X.toD7.sp.X' L.βX h) (show GL (Fin (X.B.R.N X.B.R.m - 1)) (Lev.EAf X.toD7) from x.1) := by sorry
