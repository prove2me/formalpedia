-- Prove2me | Theorems.hex_cb.hex_32.Thm_UpperTheory_ConvolutionTheory_BW_Pair_height_lev
-- name    : UpperTheory.ConvolutionTheory.BW.Pair.height_lev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:55:24.983865+00:00
-- url     : https://prove2.me/theorems/cb320b79-dff0-5944-bec3-37497da85aa4
-- title:
--   Pair: height lev
-- statement:
--   The Pair construction uses the height lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/ContinuousLev.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/ContinuousLev.lean#L71-L78

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingFiniteAdelicGLCompatContinuous
import Definitions.hex_44.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HeightBlockEmbeddingLe
import Definitions.hex_d7.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ContinuousConstantTerm
import Definitions.hex_b0.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermLeviRationalLeftInvariant
import Definitions.hex_7e.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HasModerateGrowthConstantTerm
import Definitions.hex_83.hex_c1.Def_Development_AutomorphicArithmetic_WhittakerHecke_BlockDiagonalEqLeviEmbedding
import Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core (qht)
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.Pair
variable {E : Type} [Field E] [NumberField E] {r s : ℕ}

theorem UpperTheory.ConvolutionTheory.BW.Pair.height_lev (x : AdelicGLn.AdelicGL E r) (m : AdelicGLn.AdelicGL E s) :
    AutomorphicForm.height (K := E) (lev (Ad E) r s (x, m)) ≤
      AutomorphicForm.heightConst E (r + s) * AutomorphicForm.height x * AutomorphicForm.height m := by sorry
