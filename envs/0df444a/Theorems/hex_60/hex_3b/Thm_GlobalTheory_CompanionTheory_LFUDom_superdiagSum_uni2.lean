-- Prove2me | Theorems.hex_60.hex_3b.Thm_GlobalTheory_CompanionTheory_LFUDom_superdiagSum_uni2
-- name    : GlobalTheory.CompanionTheory.LFUDom.superdiagSum_uni2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:11.488486+00:00
-- url     : https://prove2.me/theorems/603bf6d8-14f4-51f8-9c33-aa9751284489
-- title:
--   LFUDom: superdiag Sum uni2
-- statement:
--   The LFUDom construction uses the superdiag Sum uni2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerUnipotentEquivariantHolds.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerUnipotentEquivariantHolds.lean#L29-L31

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

theorem GlobalTheory.CompanionTheory.LFUDom.superdiagSum_uni2 {F : Type} [Field F] (y : F) :
    Whittaker.superdiagSum ((Ad3.uni2 y : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = y := by sorry
