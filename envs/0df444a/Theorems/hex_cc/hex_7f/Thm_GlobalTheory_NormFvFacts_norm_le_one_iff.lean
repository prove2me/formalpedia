-- Prove2me | Theorems.hex_cc.hex_7f.Thm_GlobalTheory_NormFvFacts_norm_le_one_iff
-- name    : GlobalTheory.NormFvFacts.norm_le_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:38:32.38114+00:00
-- url     : https://prove2.me/theorems/cc7faaaf-ac1d-5cea-bb2c-d57a68113f05
-- title:
--   Norm Fv Facts: norm le one iff
-- statement:
--   The Norm Fv Facts construction uses the norm le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqInv.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqInv.lean#L30-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_00.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvApply
import Definitions.hex_cc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodPlace
import Definitions.hex_66.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShellInt
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory.PoleFactor
open GlobalTheory GlobalTheory.NormFvFacts

theorem GlobalTheory.NormFvFacts.norm_le_one_iff (F : Type) [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (x : Fv F v) : ‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers F := by sorry
