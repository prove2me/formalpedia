-- Prove2me | Theorems.hex_8b.hex_c4.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Cpt_isCompact_bounded
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.isCompact_bounded
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:48:51.849286+00:00
-- url     : https://prove2.me/theorems/8bc4fa1a-118d-5536-ab37-cb4c417d9445
-- title:
--   Cpt: is Compact bounded
-- statement:
--   The Cpt construction uses the is Compact bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportCompactBoundedEntries.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportCompactBoundedEntries.lean#L16-L34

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

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.isCompact_bounded (R M : ℝ) :
    IsCompact {g : GL (Fin 2) F | (∀ i j, (modulus (g.val i j) : ℝ) ≤ R) ∧
      ∀ i j, (modulus ((g⁻¹ : GL (Fin 2) F).val i j) : ℝ) ≤ M} := by sorry
