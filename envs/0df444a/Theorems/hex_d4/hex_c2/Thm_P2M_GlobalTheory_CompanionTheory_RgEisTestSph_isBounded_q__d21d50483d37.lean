-- Prove2me | Theorems.hex_d4.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_RgEisTestSph_isBounded_q__d21d50483d37
-- name    : P2M_GlobalTheory_CompanionTheory_RgEisTestSph_isBounded_q__d21d50483d37
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:02:22.440258+00:00
-- url     : https://prove2.me/theorems/d4c29b30-4386-5e53-ae93-079393198315
-- title:
--   P2 M Global Theory Companion Theory Rg Eis Test Sph is Bounded q  d21d50483d37: P2 M Global Theory Companion Theory Rg Eis Test Sph is Bounded q  d21d50483d37
-- statement:
--   The P2 M Global Theory Companion Theory Rg Eis Test Sph is Bounded q  d21d50483d37 construction uses the P2 M Global Theory Companion Theory Rg Eis Test Sph is Bounded q  d21d50483d37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L64-L68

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

theorem P2M_GlobalTheory_CompanionTheory_RgEisTestSph_isBounded_q__d21d50483d37 (c : ℝ) : Bornology.IsBounded {u : mixedSpace k | q₀ u ≤ c} := by sorry

alias «GlobalTheory».«CompanionTheory».«RgEisTestSph».«isBounded_q₀» := P2M_GlobalTheory_CompanionTheory_RgEisTestSph_isBounded_q__d21d50483d37
