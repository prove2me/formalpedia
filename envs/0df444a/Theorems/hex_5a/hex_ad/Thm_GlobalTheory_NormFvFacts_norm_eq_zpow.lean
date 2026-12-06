-- Prove2me | Theorems.hex_5a.hex_ad.Thm_GlobalTheory_NormFvFacts_norm_eq_zpow
-- name    : GlobalTheory.NormFvFacts.norm_eq_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:38:50.951894+00:00
-- url     : https://prove2.me/theorems/5aad75d8-d9b7-583f-84e6-44bdf4f2b773
-- title:
--   Norm Fv Facts: norm eq zpow
-- statement:
--   The Norm Fv Facts construction uses the norm eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqInv.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqInv.lean#L23-L28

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
import Theorems.hex_cd.hex_45.Thm_GlobalTheory_AdicNormZpowEstimates_norm_eq_zpow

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

theorem GlobalTheory.NormFvFacts.norm_eq_zpow (F : Type) [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (x : Fv F v) (hx : x ≠ 0) : ∃ k : ℤ, ‖x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ k := by sorry
