-- Prove2me | Theorems.hex_96.hex_51.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_iF_sub
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.LocC.iF_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:29:12.716462+00:00
-- url     : https://prove2.me/theorems/965186cb-a8f1-5946-91ea-f1124c0f305e
-- title:
--   Loc C: i F sub
-- statement:
--   The Loc C construction uses the i F sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageVanishesClosedCell.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageVanishesClosedCell.lean#L33-L34

import Mathlib
import Definitions.hex_bf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact
import Definitions.hex_79.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesClosedCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocC
open MeasureTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.SmIntEl GlobalTheory.CompanionTheory.MirFourier ValuativeRel
attribute [local instance] instMSpi instBSpi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}

theorem GlobalTheory.CompanionTheory.BZPhiPG.LocC.iF_sub (ψ : AddChar k Circle) (hψ : Continuous ψ) (a b : XS τ σ) : iF ψ (a - b) = iF ψ a - iF ψ b := by sorry
