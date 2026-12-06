-- Prove2me | Theorems.hex_49.hex_96.Thm_P2M_GlobalTheory_WittReflect_cT_add__605838d13b1d
-- name    : P2M_GlobalTheory_WittReflect_cT_add__605838d13b1d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:06:47.383813+00:00
-- url     : https://prove2.me/theorems/4996d4b4-23bc-5155-8ffb-4b3788f6218b
-- title:
--   P2 M Global Theory Witt Reflect c T add  605838d13b1d: P2 M Global Theory Witt Reflect c T add  605838d13b1d
-- statement:
--   The P2 M Global Theory Witt Reflect c T add  605838d13b1d construction uses the P2 M Global Theory Witt Reflect c T add  605838d13b1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMovesIsotropicLineToScalar.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMovesIsotropicLineToScalar.lean#L19-L21

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_24.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMovesIsotropicLineToScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.WittReflect
open Matrix
variable {E : Type} [Field E]

theorem P2M_GlobalTheory_WittReflect_cT_add__605838d13b1d (s : E →+* E) {m p : Type} (M N : Matrix m p E) :
    Formalism.UG.cT s (M + N) = Formalism.UG.cT s M + Formalism.UG.cT s N := by sorry

alias «GlobalTheory».«WittReflect».«cT_add'» := P2M_GlobalTheory_WittReflect_cT_add__605838d13b1d
