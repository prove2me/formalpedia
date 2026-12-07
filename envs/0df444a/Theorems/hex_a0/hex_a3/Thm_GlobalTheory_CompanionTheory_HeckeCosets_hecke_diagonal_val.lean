-- Prove2me | Theorems.hex_a0.hex_a3.Thm_GlobalTheory_CompanionTheory_HeckeCosets_hecke_diagonal_val
-- name    : GlobalTheory.CompanionTheory.HeckeCosets.hecke_diagonal_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:54.69228+00:00
-- url     : https://prove2.me/theorems/a0a34ae9-5c1a-5383-b9b7-53ce9b9a0e96
-- title:
--   Hecke Cosets: hecke diagonal val
-- statement:
--   The Hecke Cosets construction uses the hecke diagonal val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L158-L161

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.HeckeCosets.hecke_diagonal_val (ϖ : Fˣ) :
    (dg2 1 ϖ : Matrix (Fin 2) (Fin 2) F) = !![1, 0; 0, (ϖ : F)] := by sorry
