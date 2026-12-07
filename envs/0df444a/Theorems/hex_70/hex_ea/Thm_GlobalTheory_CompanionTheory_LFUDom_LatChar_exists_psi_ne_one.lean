-- Prove2me | Theorems.hex_70.hex_ea.Thm_GlobalTheory_CompanionTheory_LFUDom_LatChar_exists_psi_ne_one
-- name    : GlobalTheory.CompanionTheory.LFUDom.LatChar.exists_psi_ne_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:34.917057+00:00
-- url     : https://prove2.me/theorems/70ea72eb-ff6c-5fe3-89af-ba33e9a18836
-- title:
--   Lat Char: exists psi ne one
-- statement:
--   The Lat Char construction uses the exists psi ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeCharacterIntegralZero.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeCharacterIntegralZero.lean#L16-L26

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_5e.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCharacterIntegralZero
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
open GlobalTheory.CompanionTheory.LFUDom
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom GlobalTheory.CompanionTheory.LFUDom.LatChar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFUDom.LatChar.exists_psi_ne_one {ψ : AddChar F Circle} (hψ : Ad3.IsStd ψ) :
    ∃ w : F, w ≠ 0 ∧ -1 ≤ ord w ∧ ψ w ≠ 1 := by sorry
