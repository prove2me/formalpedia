-- Prove2me | Theorems.hex_4c.hex_9e.Thm_P2M_GlobalTheory_CompanionTheory_RgEisTestSph_norm_le_sqrt_q__38ebe3ba5f03
-- name    : P2M_GlobalTheory_CompanionTheory_RgEisTestSph_norm_le_sqrt_q__38ebe3ba5f03
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:23.137219+00:00
-- url     : https://prove2.me/theorems/4c9eb3b0-ad0e-5a5a-a7a5-68521ccc112a
-- title:
--   P2 M Global Theory Companion Theory Rg Eis Test Sph norm le sqrt q  38ebe3ba5f03: P2 M Global Theory Companion Theory Rg Eis Test Sph norm le sqrt q  38ebe3ba5f03
-- statement:
--   The P2 M Global Theory Companion Theory Rg Eis Test Sph norm le sqrt q  38ebe3ba5f03 construction uses the P2 M Global Theory Companion Theory Rg Eis Test Sph norm le sqrt q  38ebe3ba5f03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L56-L62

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

theorem P2M_GlobalTheory_CompanionTheory_RgEisTestSph_norm_le_sqrt_q__38ebe3ba5f03 (u : mixedSpace k) : ‖u‖ ≤ Real.sqrt (q₀ u) := by sorry

alias «GlobalTheory».«CompanionTheory».«RgEisTestSph».«norm_le_sqrt_q₀» := P2M_GlobalTheory_CompanionTheory_RgEisTestSph_norm_le_sqrt_q__38ebe3ba5f03
