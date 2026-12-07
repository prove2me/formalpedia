-- Prove2me | Theorems.hex_6b.hex_5b.Thm_GlobalTheory_CompanionTheory_LFUDom_whittaker_torus_value_formula
-- name    : GlobalTheory.CompanionTheory.LFUDom.whittaker_torus_value_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:36.27005+00:00
-- url     : https://prove2.me/theorems/6b5b7dfd-5824-598b-9b21-f117abd50f73
-- title:
--   LFUDom: whittaker torus value formula
-- statement:
--   The LFUDom construction uses the whittaker torus value formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTorusValueFormulaHolds.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTorusValueFormulaHolds.lean#L11-L42

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_58.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTorusValueFormulaHolds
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

theorem GlobalTheory.CompanionTheory.LFUDom.whittaker_torus_value_formula (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (ψ : AddChar F Circle) (hψ : Ad3.IsStd ψ) (ν : Fˣ →* ℂˣ) (a b : ℤ) :
    (b ≤ a → Ad3.LFS.s2 ψ ν (torusPow F 2 ![a, b]) =
      sqrtQ F ^ (-(a - b)) * evalAt ![ν (unifUnit F), (ν (unifUnit F))⁻¹] (schur ![a, b])) ∧
    (a < b → Ad3.LFS.s2 ψ ν (torusPow F 2 ![a, b]) = 0) := by sorry
