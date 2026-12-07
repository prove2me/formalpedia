-- Prove2me | Theorems.hex_8d.hex_4f.Thm_P2M_GlobalTheory_TranslateCoefInversion_symplOH_skew__61cd9a07e29f
-- name    : P2M_GlobalTheory_TranslateCoefInversion_symplOH_skew__61cd9a07e29f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:57:29.365043+00:00
-- url     : https://prove2.me/theorems/8d4ff375-61e4-501c-9769-389f12ed274f
-- title:
--   P2 M Global Theory Translate Coef Inversion sympl OH skew  61cd9a07e29f: P2 M Global Theory Translate Coef Inversion sympl OH skew  61cd9a07e29f
-- statement:
--   The P2 M Global Theory Translate Coef Inversion sympl OH skew  61cd9a07e29f construction uses the P2 M Global Theory Translate Coef Inversion sympl OH skew  61cd9a07e29f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierInversionThetaMatrixCoeffRationalTranslat.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierInversionThetaMatrixCoeffRationalTranslat.lean#L25-L29

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_11.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotientSummable
import Definitions.hex_28.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotient
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_60.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionThetaMatrixCoeffRationalTranslat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.TranslateCoefInversion
variable {D : D7} {S T : HSp D}

theorem P2M_GlobalTheory_TranslateCoefInversion_symplOH_skew__61cd9a07e29f (x y : WO S T) : symplOH S T y x = -symplOH S T x y := by sorry

alias «GlobalTheory».«TranslateCoefInversion».«symplOH_skew'» := P2M_GlobalTheory_TranslateCoefInversion_symplOH_skew__61cd9a07e29f
