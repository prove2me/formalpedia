-- Prove2me | Theorems.hex_b5.hex_1e.Thm_GlobalTheory_CompanionTheory_CutOff_Split_nuInf_eq
-- name    : GlobalTheory.CompanionTheory.CutOff.Split.nuInf_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:20:57.781492+00:00
-- url     : https://prove2.me/theorems/b51e46ad-ee84-5343-a74e-30c6005a4cac
-- title:
--   Split: nu Inf eq
-- statement:
--   The Split construction uses the nu Inf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicVectorIntegralProduct.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicVectorIntegralProduct.lean#L19-L20

import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_27.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProduct
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker GlobalTheory.CompanionTheory.CutOff
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CutOff GlobalTheory.CompanionTheory.CutOff.Split
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CompanionTheory.CutOff.Split.nuInf_eq (k : ℕ) :
    nuInf E k = (Measure.pi fun _ : Fin k => GroundTheory.Global.infiniteAdeleMeasure E).map (rowEquiv E k) := by sorry
