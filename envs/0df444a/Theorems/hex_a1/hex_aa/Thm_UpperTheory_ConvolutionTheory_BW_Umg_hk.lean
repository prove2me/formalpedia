-- Prove2me | Theorems.hex_a1.hex_aa.Thm_UpperTheory_ConvolutionTheory_BW_Umg_hk
-- name    : UpperTheory.ConvolutionTheory.BW.Umg.hk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:40:32.756761+00:00
-- url     : https://prove2.me/theorems/a1aa6120-fe3c-5a35-aa16-05a10a0fe213
-- title:
--   Umg: hk
-- statement:
--   The Umg construction uses the hk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/DatCons.lean#L147-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/DatCons.lean#L147-L147

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Definitions.hex_33.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction UpperTheory.V.Cm
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)} {n r s : ℕ}

theorem UpperTheory.ConvolutionTheory.BW.Umg.hk {φ : Sm E n} (h : Umg φ) (w : Pl E) (j : ℕ) : Umg (hk n w j φ) := by sorry
