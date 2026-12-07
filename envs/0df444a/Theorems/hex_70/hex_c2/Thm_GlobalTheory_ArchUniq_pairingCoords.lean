-- Prove2me | Theorems.hex_70.hex_c2.Thm_GlobalTheory_ArchUniq_pairingCoords
-- name    : GlobalTheory.ArchUniq.pairingCoords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:56:50.962616+00:00
-- url     : https://prove2.me/theorems/70c25684-ff14-5c5c-8481-d5a44ec7d1f8
-- title:
--   Arch Uniq: pairing Coords
-- statement:
--   The Arch Uniq construction uses the pairing Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetaplecticTransfer.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetaplecticTransfer.lean#L16-L21

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_42.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSymplecticSplitting
import Definitions.hex_34.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPairingCoordinatesSchrodingerFollandStatement
import Definitions.hex_ac.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticGroupMatrixOfPreservesPhaseSpaceStatement
import Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq
open GlobalTheory.RealWeil

theorem GlobalTheory.ArchUniq.pairingCoords : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P : V → V → ℝ), GlobalTheory.ArchUniq.IsPairing P → ∀ n : ℕ, Module.finrank ℝ V = n →
    ∃ (C : V ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ : (V × V) ≃ₗ[ℝ] (Fin n ⊕ Fin n → ℝ)),
      (∀ v v', GlobalTheory.RealWeil.sympl (φ v) (φ v') = -GlobalTheory.ArchUniq.omega P v v') ∧
      ∀ v (f : EuclideanSpace ℝ (Fin n) → ℂ),
        GlobalTheory.ArchUniq.schrF P v (f ∘ C) = GlobalTheory.RealWeil.rhoFun (φ v) f ∘ C := by sorry
