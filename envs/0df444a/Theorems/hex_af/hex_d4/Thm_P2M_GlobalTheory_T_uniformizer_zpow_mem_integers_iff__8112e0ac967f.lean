-- Prove2me | Theorems.hex_af.hex_d4.Thm_P2M_GlobalTheory_T_uniformizer_zpow_mem_integers_iff__8112e0ac967f
-- name    : P2M_GlobalTheory_T_uniformizer_zpow_mem_integers_iff__8112e0ac967f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:48.974923+00:00
-- url     : https://prove2.me/theorems/afd42fa8-7e9f-55d0-8a8a-b23418bf5370
-- title:
--   P2 M Global Theory T uniformizer zpow mem integers iff  8112e0ac967f: P2 M Global Theory T uniformizer zpow mem integers iff  8112e0ac967f
-- statement:
--   The P2 M Global Theory T uniformizer zpow mem integers iff  8112e0ac967f construction uses the P2 M Global Theory T uniformizer zpow mem integers iff  8112e0ac967f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerZpowMemIntegersIffStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerZpowMemIntegersIffStatement.lean#L11-L12

import Mathlib
import Definitions.hex_95.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerZpowMemIntegersIff
import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_e1.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerZpowMemIntegersIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_uniformizer_zpow_mem_integers_iff__8112e0ac967f : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (z : ℤ), (GLnLocal.uniformizer F : F) ^ z ∈ 𝒪[F] ↔ 0 ≤ z := by sorry

alias «GlobalTheory».«T».«uniformizer_zpow_mem_integers_iff'» := P2M_GlobalTheory_T_uniformizer_zpow_mem_integers_iff__8112e0ac967f
