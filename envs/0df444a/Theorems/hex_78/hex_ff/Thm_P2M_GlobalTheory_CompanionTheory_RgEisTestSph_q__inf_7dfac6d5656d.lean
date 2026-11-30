-- Prove2me | Theorems.hex_78.hex_ff.Thm_P2M_GlobalTheory_CompanionTheory_RgEisTestSph_q__inf_7dfac6d5656d
-- name    : P2M_GlobalTheory_CompanionTheory_RgEisTestSph_q__inf_7dfac6d5656d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:02:21.269998+00:00
-- url     : https://prove2.me/theorems/78ffd3f1-117d-55d7-9033-dec67160d4ac
-- title:
--   P2 M Global Theory Companion Theory Rg Eis Test Sph q  inf 7dfac6d5656d: P2 M Global Theory Companion Theory Rg Eis Test Sph q  inf 7dfac6d5656d
-- statement:
--   The P2 M Global Theory Companion Theory Rg Eis Test Sph q  inf 7dfac6d5656d construction uses the P2 M Global Theory Companion Theory Rg Eis Test Sph q  inf 7dfac6d5656d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L131-L137

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap ContDiff Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisTestSph
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix PositivityTheory.RgEis
variable {k : Type} [Field k] [NumberField k]

theorem P2M_GlobalTheory_CompanionTheory_RgEisTestSph_q__inf_7dfac6d5656d (a : 𝔸[k]) : q₀ (homeomorphMixedSpace k a.1) =
    ∑ w : InfinitePlace k, ‖(adStd k).φ w a‖ ^ 2 := by sorry

alias «GlobalTheory».«CompanionTheory».«RgEisTestSph».«q₀_inf» := P2M_GlobalTheory_CompanionTheory_RgEisTestSph_q__inf_7dfac6d5656d
