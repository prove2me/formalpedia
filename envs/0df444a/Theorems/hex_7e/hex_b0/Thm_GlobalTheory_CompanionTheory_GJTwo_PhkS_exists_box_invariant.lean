-- Prove2me | Theorems.hex_7e.hex_b0.Thm_GlobalTheory_CompanionTheory_GJTwo_PhkS_exists_box_invariant
-- name    : GlobalTheory.CompanionTheory.GJTwo.PhkS.exists_box_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:08.866471+00:00
-- url     : https://prove2.me/theorems/7eb0ace9-ac61-5b7d-b645-76438922d642
-- title:
--   Phk S: exists box invariant
-- statement:
--   The Phk S construction uses the exists box invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L62-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L62-L72

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelBoundedCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.PhkS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GJTwo.PhkS.exists_box_invariant {Φ : Matrix (Fin 2) (Fin 2) F → ℂ} (hΦ : SB2 Φ) :
    ∃ n : ℤ, ∀ z ∈ GodementSectionLocal.box F n, ∀ r r₂ : Fin 2 → F,
      Φ (what₂ (r + z) r₂) = Φ (what₂ r r₂) := by sorry
