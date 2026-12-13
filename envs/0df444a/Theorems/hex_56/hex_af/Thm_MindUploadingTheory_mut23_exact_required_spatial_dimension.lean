-- Prove2me | Theorems.hex_56.hex_af.Thm_MindUploadingTheory_mut23_exact_required_spatial_dimension
-- name    : MindUploadingTheory.mut23_exact_required_spatial_dimension
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:31:28.629207+00:00
-- url     : https://prove2.me/theorems/56af1fcd-ef7b-5752-8db3-c925574edf1f
-- title:
--   B06: exact minimum linear output dimension and spectral attainment
-- statement:
--   For positive sorted decay rates, nonnegative initial and forcing budgets and tolerance, and a nonempty finite observation interval, the minimum dimension among fixed linear output spaces equals the number of modal endpoint radii strictly exceeding the tolerance. The span of that many slowest modes attains the bound and has exactly that dimension. Both k=0 and k=n remain valid cases.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source B06 and B06-L1/L2. The exact finite passive modal width problem and nonlinear fibre criterion are explicit mathematical specifications. No full cable-PDE or biological minimum-dimension theorem is attributed to the cited experiments.

import Definitions.hex_8f.hex_8d.Def_MUT_PassiveModalReduction
open scoped BigOperators
open MeasureTheory Set Filter

namespace MindUploadingTheory

theorem mut23_exact_required_spatial_dimension {n : ℕ} (hn : 0 < n) (rates : Fin n → ℝ)
    (hrates : ∀ i, 0 < rates i) (hsort : Monotone rates)
    (A B t₀ T ε : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T) (hε : 0 ≤ ε) :
    let kstar := MUT_RequiredModalDimension rates A B t₀ T ε
    (∀ k : ℕ,
      (∃ W : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ W ≤ k ∧
        MUT_ModalAccuracy rates A B t₀ T ε W) ↔ kstar ≤ k) ∧
    Module.finrank ℝ (MUT_HeadSpace n kstar) = kstar ∧
    MUT_ModalAccuracy rates A B t₀ T ε (MUT_HeadSpace n kstar) := by sorry

end MindUploadingTheory
