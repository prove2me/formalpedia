-- Prove2me | Theorems.hex_68.hex_df.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_CellFubini_Ff_cell
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini.Ff_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:17.710484+00:00
-- url     : https://prove2.me/theorems/68df4fd0-821d-556a-9e21-80b43a81eee4
-- title:
--   Cell Fubini: Ff cell
-- statement:
--   The Cell Fubini construction uses the Ff cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftRightPartialFourierIntegralEq.lean#L46-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftRightPartialFourierIntegralEq.lean#L46-L61

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralGL2EqFiberCoordinates
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_6e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftRightPartialFourierIntegralEq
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini.Ff_cell {ψ : AddChar F Circle} (A : GL (Fin 2) F → ℂ)
    (P : GL (Fin 2) F → Matrix (Fin 2) (Fin 2) F → ℂ)
    (hA : ∀ u z, A (uni2 u * z) = (ψ u : ℂ) * A z)
    (hP : ∀ u z M, P (uni2 u * z) M = P z ((uni2 (-u)).val * M))
    (B : (Matrix (Fin 2) (Fin 2) F → ℂ) → ℂ) (r : Fin 2 → F) (x y : F) (h : ¬ (y = 0 ∨ r 1 = 0)) :
    GJTwo.Ff (fun z => A z * B (P z)) (r, x, y) =
      (A (dg2 (Units.mk0 y (fun e => h (Or.inl e))) 1 * hr r) *
          (((modulus y : ℝ) ^ (-2 : ℤ) : ℝ) : ℂ)) *
        ((ψ x : ℂ) * B (fun M => P (dg2 (Units.mk0 y (fun e => h (Or.inl e))) 1 * hr r)
          ((uni2 (-x)).val * M))) := by sorry
