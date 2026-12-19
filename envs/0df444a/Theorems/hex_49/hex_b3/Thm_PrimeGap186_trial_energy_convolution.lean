-- Prove2me | Theorems.hex_49.hex_b3.Thm_PrimeGap186_trial_energy_convolution
-- name    : PrimeGap186.trial_energy_convolution
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:37:48.745353+00:00
-- url     : https://prove2.me/theorems/49b3d20b-5058-536e-b131-8d85c9e4e8ac
-- title:
--   Exact angular moment convolution for the 40-coordinate trial energy
-- statement:
--   For any dimension (with fixed radial shift 20, as needed at dimension 40) and arbitrary real one-coordinate tables, the unnormalized trial energy equals a sum over total indices and pairs of the eleven angular signatures. The moments are computed by forty steps of a one-coordinate convolution, splitting the multiset of exponents with multiplicities. This is an exact algebraic identity independent of the analytic cell masses.
-- source:
--   Energy subgoal of Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/99ed0cf2-3720-5941-879a-3efa3471dec5 . Trial definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem trial_energy_convolution (d : ℕ) :
    let r := fun j : Fin d → Fin 98264 => ∑ i, (j i).val
    let K := fun t : ℕ => if t ≤ 89196 then 68225 else if t ≤ 95598 then 49152 else 46580
    let H := fun j : Fin d → Fin 98264 =>
      (∏ i : Fin d, (trialProfileValue (j i).val : ℝ)) *
        ∑ s : Fin 11,
          (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
            (((r j : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
          angularMonomial (trialAngularSignature s) (fun i => (trialCellMidpoint (j i).val : ℝ))
    let F := fun w : ℕ → Fin 98264 → ℝ =>
      (∑ j : Fin d → Fin 98264 with r j ≤ 98263,
        (∏ i, w (K (r j)) (j i)) * (H j)^2)
    let T := fun j : Fin 98264 => (trialCellMidpoint j.val : ℝ)
    let A := fun (w : ℕ → Fin 98264 → ℝ) (k : ℕ) (j : Fin 98264) =>
      w k j * (trialProfileValue j.val : ℝ) ^ 2
    let C := fun (r : ℕ) (s : Fin 11) =>
      (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
        (((r : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10)
    let M := fun (a : Fin 98264 → ℝ) =>
      Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin 98264 with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun e => T j ^ e)).prod * m (r - j.val) p.2)).sum) d
    let G := fun w : ℕ → Fin 98264 → ℝ =>
      ∑ r ∈ Finset.range 98264, ∑ b, ∑ e, C r b * C r e *
        M (A w (K r)) r (trialAngularSignature b + trialAngularSignature e)
    ∀ w, F w = G w := by sorry

end PrimeGap186
