-- Prove2me | Theorems.hex_54.hex_7c.Thm_GRH_primitive_dyadic_grids_outside_signed_character_prefix_tables
-- name    : GRH.primitive_dyadic_grids_outside_signed_character_prefix_tables
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-28T01:47:54.24904+00:00
-- url     : https://prove2.me/theorems/547c0548-4149-52f3-9c84-6ac5a076f7e3
-- title:
--   Primitive dyadic grids beyond the signed character-prefix certificate
-- statement:
--   For an oriented primitive nonprincipal Dirichlet character, a dyadic rectangle beyond the previous four arithmetic criteria and quartic conductor-29 first grid has a reduced finite-grid certificate whenever no signed integer period table at a positive multiple of its conductor already passes the finite Abel budget. This is the remaining uniform obligation.
-- source:
--   Refines the open reduced-grid target https://prove2.me/theorems/c31726a9-3ee5-5a30-a77b-c12dcd2b8a58 using the proved cyclic table identity https://prove2.me/theorems/5bced73f-d867-4119-aefe-2ca27a4886ff . The individual-prefix analytic estimate uses elementary tail lemmas from the Alpöge–Claude source release.

import Definitions.hex_c0.hex_8c.Def_GRH_DyadicCharacterGrid
import Definitions.hex_74.hex_d4.Def_GRH_DirichletPeriod
import Definitions.hex_45.hex_56.Def_GRH_WeightedEnergy

open GRH.DyadicCharacterGrid

theorem GRH.primitive_dyadic_grids_outside_signed_character_prefix_tables
    (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d) (hp : ψ.IsPrimitive) (hn : ψ≠1)
    (ho : Oriented ψ) (k : ℕ)
    (hgap : ¬ GRH.DirichletPeriod.Covers d (left (0.8749570698:ℝ) (index k)) ((index k:ℝ)+1))
    (hw : ¬ GRH.DirichletPrefix.Covers d (left (0.8749570698:ℝ) (index k)) (0.8749570698:ℝ) ((index k:ℝ)+1))
    (hm : ¬ GRH.CharacterMoment.Covers d (left (0.8749570698:ℝ) (index k)) (0.8749570698:ℝ) ((index k:ℝ)+1))
    (he : ¬ GRH.WeightedEnergy.Covers d (left (0.8749570698:ℝ) (index k)) (0.8749570698:ℝ) ((index k:ℝ)+1))
    (h29 : ¬ (index k=0 ∧ d=29 ∧ (ψ 2=Complex.I ∨ ψ 2= -Complex.I)))
    (hout : ¬ (let b : ℝ := 0.8749570698
               let a := left b (index k)
               let H := ((index k : ℝ) + 1)
               ∃ (ξ : DirichletCharacter ℤ d) (Q M R D p t v w : ℕ) (A : ℕ → ℤ) (u : ℕ → ℕ),
               ψ = ξ.ringHomComp (Int.castRingHom ℂ) ∧ 0 < Q ∧ d ∣ Q ∧ 0 < D ∧
               0 < p ∧ 0 < t ∧ 0 < w ∧ (p : ℝ) / t ≤ a ∧
               b^2 + H^2 ≤ (((v : ℝ) / w) * ((p : ℝ) / t))^2 ∧ A 0 = -1 ∧
               (∀ i : Fin Q, let j := (i.val + 1) % Q
                 A j = A i.val + if j.Coprime Q then ξ (j : ZMod d) else 0) ∧
               (∀ i : Fin Q, (A i.val).natAbs ≤ R) ∧ GRH.DirichletPrefix.Table M D p t u ∧
               v * GRH.CharacterMoment.mass Q M R (fun n => (A n).natAbs) u < w * D)) :
    ∃ m : ℕ, Checks ψ (left (0.8749570698:ℝ) (index k)) (0.8749570698:ℝ) ((index k:ℝ)+1) m := by sorry
