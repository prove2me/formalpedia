-- Prove2me | Theorems.hex_a8.hex_c8.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Cpt_inv_entries_le
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.inv_entries_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:48:17.174631+00:00
-- url     : https://prove2.me/theorems/a8c84388-a4bf-56c2-91d6-0fa0b03f85bc
-- title:
--   Cpt: inv entries le
-- statement:
--   The Cpt construction uses the inv entries le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportCompactBoundedEntries.lean#L79-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportCompactBoundedEntries.lean#L79-L132

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_47.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.inv_entries_le (x : F) (a b : Fˣ) (κ : GL (Fin 2) F) (hκ : κ ∈ GLnLocal.integralGL F 2)
    (R B : ℝ) (hab : (modulus ((a * b⁻¹ : Fˣ) : F) : ℝ) ≤ B)
    (h1 : ∀ i j, (modulus ((uni2 x * dg2 a b * κ).val i j) : ℝ) ≤ R)
    (h2 : ∀ i, (modulus ((((uni2 x * dg2 a b * κ)⁻¹ : GL (Fin 2) F).val *ᵥ e1) i) : ℝ) ≤ R) (i j : Fin 2) :
    (modulus (((uni2 x * dg2 a b * κ)⁻¹ : GL (Fin 2) F).val i j) : ℝ) ≤
      max (max R (B * R)) (R * (B * R) * R) := by sorry
