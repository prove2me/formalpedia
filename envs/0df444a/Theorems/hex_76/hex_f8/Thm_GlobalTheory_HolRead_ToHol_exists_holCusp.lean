-- Prove2me | Theorems.hex_76.hex_f8.Thm_GlobalTheory_HolRead_ToHol_exists_holCusp
-- name    : GlobalTheory.HolRead.ToHol.exists_holCusp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:52:06.959194+00:00
-- url     : https://prove2.me/theorems/76f81359-4125-55ff-81c3-bb266d7e6e59
-- title:
--   To Hol: exists hol Cusp
-- statement:
--   The To Hol construction uses the exists hol Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterExpansionWeightCompat.lean#L56-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterExpansionWeightCompat.lean#L56-L119

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_60.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFormFrameExpansionStatement
import Definitions.hex_eb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSectionInSpanOfGapStatement
import Definitions.hex_ba.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicExpansionInDictionaryStatement
import Definitions.hex_61.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.ToHol

theorem GlobalTheory.HolRead.ToHol.exists_holCusp : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → Data D.host.E r) (dict : GA D V → Σ k, Frame (X k).Ψ r) (Kf : Subgroup (GA D V)) (x₀ : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (q : ℕ) (w : D.what₂.Tau → Fin V.rank → ℤ) (e : D.what₂.Tau → ℤ) (mu : GA D V → ℂ), IsInfFam θ → BaseDict θ V hr X dict Kf x₀ → Kf ≤ GfC V → (∀ k, (X k).p0 = q) → NegFirst V q x → (∀ g g', mu (g * g') = mu g * mu g') → (∀ g, ‖mu g‖ = 1) → (∀ γ ∈ GQ V, mu γ = 1) → (∀ k ∈ Kf, mu k = 1) → (∀ u ∈ GinfC V, mu u = ∏ ρ, (archM V (θ ρ) u).det ^ (-(e ρ))) → (∀ k (ρ : D.what₂.Tau) (τ : (X k).Ψ), τ.1 = tauE D ρ → ∀ c : Fin V.rank, la k τ (Fin.cast hr c) = w ρ c + e ρ) → (∀ k, ∀ γ ∈ (X k).Γ, (X k).χ (la k) γ = 1) → (∀ k (τ : (X k).Ψ) (a b : Fin r), (a : ℕ) < q → q ≤ (b : ℕ) → la k τ a < la k τ b) → ∃ a : GA D V, ∀ φ : GA D V → ℂ, IsHolFor θ V x w φ → (∀ γ ∈ GQ V, ∀ g, φ (γ * g) = φ g) → (∀ k ∈ Kf, ∀ g, φ (g * k) = φ g) → (∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) → ∃ P : FDSec X, IsHolCusp X la P ∧ ∀ g, φ (g * a) = mu g * P (dict g).1 (dict g).2 := by sorry
