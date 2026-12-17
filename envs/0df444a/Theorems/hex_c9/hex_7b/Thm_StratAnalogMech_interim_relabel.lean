-- Prove2me | Theorems.hex_c9.hex_7b.Thm_StratAnalogMech_interim_relabel
-- name    : StratAnalogMech.interim_relabel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:44:51.538181+00:00
-- url     : https://prove2.me/theorems/c97bcc4e-4b5d-5b7f-b2e9-55327b661a08
-- title:
--   Transport of the interim action law
-- statement:
--   Fix a prior with specified interim beliefs, a strategy profile, and measurable action and type relabellings. At every type the other players’ action law in the relabelled profile is the coordinatewise image of their law under the pushed prior:
--   $$ A_{-i}(\sigma',F\mid t_i)=(\alpha_{-i})_\# A_{-i}(\sigma,\tau_\#F\mid \tau_i(t_i)). $$
--   This identifies the opponents’ distribution faced by corresponding deviations.
-- source:
--   Feffer and Tokarski, https://arxiv.org/pdf/2605.12802v2, Appendix B.3, p. 38, displayed interim-law identity.

import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations

open MeasureTheory ProbabilityTheory StratAnalogMech
variable {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
  {T : I → Type} [∀ i, MeasurableSpace (T i)] {E : Environment I Y T}
  {X X' : Mechanism E}

theorem StratAnalogMech.interim_relabel (α : ∀ i, X.A i ≃ᵐ X'.A i) (τ : ∀ i, T i ≃ᵐ T i)
    (F : Prior T) (σ : Strategy X) (i : I) (t : T i) :
    othersLaw X' (relabelStrategy α τ σ) F i t =
      (othersLaw X σ (F.push τ) i (τ i t)).map
        (fun a (j : {j // j ≠ i}) => α j.val (a j)) := by sorry
