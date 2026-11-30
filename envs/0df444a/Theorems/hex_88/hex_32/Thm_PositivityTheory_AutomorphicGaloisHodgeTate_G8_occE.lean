-- Prove2me | Theorems.hex_88.hex_32.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_occE
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.occE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:13.062372+00:00
-- url     : https://prove2.me/theorems/8832ca89-2bc6-5894-834f-fb25843a9167
-- title:
--   G8: occ E
-- statement:
--   The G8 construction uses the occ E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CoordsOfCommonEigenvector.lean#L114-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CoordsOfCommonEigenvector.lean#L114-L207

import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
import Definitions.hex_32.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CoordsOfCommonEigenvector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix TensorProduct
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
variable {k C : Type*} [Field k] [Field C] [Algebra k C]

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.occE {U : Type*} [AddCommGroup U] [Module k U]
    {Γ m n d J : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq m] [DecidableEq n]
    (a : Γ → C →+* C) (R : Γ → Matrix m m k) (Φ : Matrix m n C) (hΦi : Function.Injective Φ.mulVec) (w : Γ → n → C)
    (hΦ : ∀ σ, (R σ).map (algebraMap k C) * Φ.map (a σ) = Φ * diagonal (w σ))
    (TV : J → Matrix m m k) (TH : J → Matrix n n k)
    (hT : ∀ j, (TV j).map (algebraMap k C) * Φ = Φ * (TH j).map (algebraMap k C)) (θ : J → k)
    (y : n → k) (hy : y ≠ 0) (c : Γ → C) (hw : ∀ σ p, y p ≠ 0 → w σ p = c σ)
    (he : ∀ j, (TH j - θ j • (1 : Matrix n n k)) ^ 1 *ᵥ y = 0)
    (E : (m → k) →ₗ[k] U) (hE : Function.Injective E) (op : J → Module.End k U) (hop : ∀ j v, op j (E v) = E (TV j *ᵥ v))
    (g : Γ → Module.End k U) (hg : ∀ σ v, g σ (E v) = E (R σ *ᵥ v))
    (V : Submodule k U) (hV : V = ⨅ j, Module.End.eigenspace (op j) (θ j)) (b : Module.Basis d k V) (ρ : Γ → Matrix d d k)
    (hρ : ∀ σ q, g σ (b q) = ∑ p, ρ σ p q • (b p).1) :
    ∃ (S : Finset k) (z : d → C), z ≠ 0 ∧ ∀ σ, (∀ x ∈ S, a σ (algebraMap k C x) = algebraMap k C x) →
      (ρ σ).map (algebraMap k C) *ᵥ (fun q => a σ (z q)) = c σ • z := by sorry
