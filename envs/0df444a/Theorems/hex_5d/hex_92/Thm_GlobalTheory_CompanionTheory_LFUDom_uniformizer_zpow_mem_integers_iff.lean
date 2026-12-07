-- Prove2me | Theorems.hex_5d.hex_92.Thm_GlobalTheory_CompanionTheory_LFUDom_uniformizer_zpow_mem_integers_iff
-- name    : GlobalTheory.CompanionTheory.LFUDom.uniformizer_zpow_mem_integers_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:25.616477+00:00
-- url     : https://prove2.me/theorems/5d927add-49ea-5214-92ea-5329b6dbd489
-- title:
--   LFUDom: uniformizer zpow mem integers iff
-- statement:
--   The LFUDom construction uses the uniformizer zpow mem integers iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerZpowMemIntegersIff.lean#L11-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerZpowMemIntegersIff.lean#L11-L47

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_95.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerZpowMemIntegersIff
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom

theorem GlobalTheory.CompanionTheory.LFUDom.uniformizer_zpow_mem_integers_iff :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (z : ℤ), (GLnLocal.uniformizer F : F) ^ z ∈ 𝒪[F] ↔ 0 ≤ z := by sorry
