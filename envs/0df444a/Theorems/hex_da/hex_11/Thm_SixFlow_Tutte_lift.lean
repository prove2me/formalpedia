-- Prove2me | Theorems.hex_da.hex_11.Thm_SixFlow_Tutte_lift
-- name    : SixFlow.Tutte.lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:53:54.41041+00:00
-- url     : https://prove2.me/theorems/da11360b-a370-50ea-b7cf-8f89151475d5
-- title:
--   Tutte: lift
-- statement:
--   **Tutte.** A nowhere-zero `ℤ/k`-flow lifts to a nowhere-zero integer flow with values in
--   `(−k, k)`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L226-L280
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L226-L280

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem SixFlow.Tutte.lift {k : ℕ} (hk : 0 < k) (φ : G.Dart → ZMod k) (ha : ∀ d, φ d.symm = -φ d)
    (hn : ∀ d, φ d ≠ 0) (hc : ∀ v, ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), φ d = 0) :
    ∃ ψ : G.Dart → ℤ, ((∀ d, ψ d.symm = -ψ d) ∧ (∀ d, ψ d ≠ 0 ∧ |ψ d| < k) ∧
      ∀ v, ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), ψ d = 0) ∧
      ∀ d, (ψ d : ZMod k) = φ d := by sorry
