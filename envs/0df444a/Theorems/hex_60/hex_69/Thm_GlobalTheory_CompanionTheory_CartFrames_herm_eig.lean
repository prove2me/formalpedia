-- Prove2me | Theorems.hex_60.hex_69.Thm_GlobalTheory_CompanionTheory_CartFrames_herm_eig
-- name    : GlobalTheory.CompanionTheory.CartFrames.herm_eig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:47:19.577838+00:00
-- url     : https://prove2.me/theorems/60691da2-916d-5cfa-b285-43b513a509db
-- title:
--   Cart Frames: herm eig
-- statement:
--   The Cart Frames construction uses the herm eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PosDefFactor.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PosDefFactor.lean#L16-L27

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_28.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PosDefFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CartFrames
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.CartFrames.herm_eig {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsHermitian) :
    ((hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ))ᴴ * (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) = 1 ∧
    (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) * ((hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ))ᴴ = 1 ∧
    A = (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) * diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      ((hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ))ᴴ := by sorry
