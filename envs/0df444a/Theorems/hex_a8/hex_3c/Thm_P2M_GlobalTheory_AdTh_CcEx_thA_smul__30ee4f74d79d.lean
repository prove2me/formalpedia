-- Prove2me | Theorems.hex_a8.hex_3c.Thm_P2M_GlobalTheory_AdTh_CcEx_thA_smul__30ee4f74d79d
-- name    : P2M_GlobalTheory_AdTh_CcEx_thA_smul__30ee4f74d79d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:19:11.379199+00:00
-- url     : https://prove2.me/theorems/a83cd52e-0dec-5232-85e1-250840d91a5e
-- title:
--   P2 M Global Theory Ad Th Cc Ex th A smul  30ee4f74d79d: P2 M Global Theory Ad Th Cc Ex th A smul  30ee4f74d79d
-- statement:
--   The P2 M Global Theory Ad Th Cc Ex th A smul  30ee4f74d79d construction uses the P2 M Global Theory Ad Th Cc Ex th A smul  30ee4f74d79d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OscillatorModelValuesFirst.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OscillatorModelValuesFirst.lean#L95-L99

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ClassSumValuesUnitOfClassSumValues
import Definitions.hex_72.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxOfIsONFr
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_6b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowGeneratorEqConstMulVacuumThetaStatement
import Definitions.hex_61.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevelStatement
import Definitions.hex_6c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFormCompatBaseEmbeddingStatement
import Definitions.hex_80.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumMultiplierConstantPerLatticeStatement
import Definitions.hex_69.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.CcEx
noncomputable section
open GlobalTheory.ClsVal.Cmp

theorem P2M_GlobalTheory_AdTh_CcEx_thA_smul__30ee4f74d79d {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} (X : Data E r)
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (a : ℂ) (φ : TF n g) (x : Frame X.Ψ r)
    (z : Fin n → Fin g → ℂ) : thA X bas idx (a • φ) x z = a * thA X bas idx φ x z := by sorry

alias «GlobalTheory».«AdTh».«CcEx».«thA_smul'» := P2M_GlobalTheory_AdTh_CcEx_thA_smul__30ee4f74d79d
