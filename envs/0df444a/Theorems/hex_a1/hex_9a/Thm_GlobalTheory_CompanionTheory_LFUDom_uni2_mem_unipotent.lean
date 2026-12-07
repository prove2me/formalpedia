-- Prove2me | Theorems.hex_a1.hex_9a.Thm_GlobalTheory_CompanionTheory_LFUDom_uni2_mem_unipotent
-- name    : GlobalTheory.CompanionTheory.LFUDom.uni2_mem_unipotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:59.379494+00:00
-- url     : https://prove2.me/theorems/a19a2b8f-d8fa-559f-836c-6fc32f89d263
-- title:
--   LFUDom: uni2 mem unipotent
-- statement:
--   The LFUDom construction uses the uni2 mem unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerUnipotentEquivariantHolds.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerUnipotentEquivariantHolds.lean#L24-L27

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerUnipotentEquivariantHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom

theorem GlobalTheory.CompanionTheory.LFUDom.uni2_mem_unipotent {F : Type} [Field F] (y : F) : Ad3.uni2 y ∈ unipotent F 2 := by sorry
