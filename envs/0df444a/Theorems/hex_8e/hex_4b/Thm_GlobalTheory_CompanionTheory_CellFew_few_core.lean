-- Prove2me | Theorems.hex_8e.hex_4b.Thm_GlobalTheory_CompanionTheory_CellFew_few_core
-- name    : GlobalTheory.CompanionTheory.CellFew.few_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:01:52.591237+00:00
-- url     : https://prove2.me/theorems/8e4b5a52-ad1d-5d12-be1e-f92737496cef
-- title:
--   Cell Few: few core
-- statement:
--   The Cell Few construction uses the few core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixEqBlockDecomposition.lean#L221-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixEqBlockDecomposition.lean#L221-L266

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_2b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixEqBlockDecomposition
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellFew
variable {D : D7} {p : ℕ}

theorem GlobalTheory.CompanionTheory.CellFew.few_core (mu : (G D p → ℂ) → ℂ) (h : G D p → ℝ) (nb : hermA D p → G D p) (hnb : IsNMap nb) (w : G D p) (hw : IsW w)
    (hInv : ∀ y, Inv (P D p) h mu (w * nb y * w⁻¹)) (e : AE D) (he2 : e * e = e) (hce : cA D e = e)
    (τ : G D p → hermS D p e) (hcell : IsCell (P D p) (cell e) τ w (fun y : hermS D p e => nb y.1))
    {m : ℕ} {Ω : Fin m → Type} [∀ i, Field (Ω i)] (φ : ∀ i, AE D →+* Ω i) (hφe : ∀ i, φ i e = 1)
    (hcrit : ∀ z : AE D, IsUnit (1 - e + e * z) ↔ ∀ i, φ i z ≠ 0)
    (hsm : ∀ V ∈ 𝓝 (0 : AE D), ∀ M : ℕ, ∃ t : Fin M → ℚ, Function.Injective t ∧ ∀ j, incA D (t j : D.host.E) * e ∈ V)
    (g : G D p) (Y : Mx D p p) (hY : adj Y = Y)
    (hy : IsUnit (Matrix.det ((1 - e) • (1 : Mx D p p) + e • (cB g - dB g * Y)))) :
    ∃ (U : Set (G D p)) (d : ℕ), IsOpen U ∧ g ∈ U ∧ (∀ q ∈ P D p, ∀ x ∈ U, q * x ∈ U) ∧ ∀ V ∈ 𝓝 (1 : G D p), ∀ M : ℕ,
      ∃ γ : Fin M → G D p, (∀ j, γ j ∈ V ∧ Inv (P D p) h mu (γ j)) ∧ ∀ x ∈ U, Set.ncard {j | x * γ j ∉ cell e} ≤ d := by sorry
