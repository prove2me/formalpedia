-- Prove2me | Theorems.hex_4e.hex_7e.Thm_GlobalTheory_Mem_R3_RowChr_ch_eq
-- name    : GlobalTheory.Mem.R3.RowChr.ch_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:06:30.808288+00:00
-- url     : https://prove2.me/theorems/4e7eb9f7-842e-5cb1-95c3-3874dee85b11
-- title:
--   Row Chr: ch eq
-- statement:
--   The Row Chr construction uses the ch eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowLevelCharacterTranslationEqFlagCharacter.lean#L233-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowLevelCharacterTranslationEqFlagCharacter.lean#L233-L240

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_df.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupleUnitaryFormsEquivPeriodRowForms
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_01.hex_fe.Def_Formalism_LocalToGlobal_Columns_DetChrOf
import Definitions.hex_4d.hex_11.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IdTransSM
import Definitions.hex_eb.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelCharacterTranslationEqFlagCharacter
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowChr

theorem GlobalTheory.Mem.R3.RowChr.ch_eq {D : D7} {T : Type} (L : Formalism.IndefR.Links.LevCh D T) (t : T) (q : (levEnv D.sp.X' L.βX (L.datXt t)).Q)
    {A B : Finset (Pl D.host.E)} (hA : L.Pg = A) (hB : L.Q t = B) :
    (levEnv D.sp.X' L.βX (L.datXt t)).ch q =
      (∏ PP ∈ A, ∏ c ∈ Finset.range D.R.m, L.chi (c + 1) PP (dBlk (blkOf D.R.r D.R.t) (c + 1)
        (redFn L.βX PP (Formalism.UG.bc (swapAE D) q.1.1)))) *
        ∏ PP ∈ B, (L.xiR t PP (dBlk (blk2 D.R.r) 1 (redFn L.βX PP (Formalism.UG.bc (swapAE D) q.1.1))))⁻¹ := by sorry
