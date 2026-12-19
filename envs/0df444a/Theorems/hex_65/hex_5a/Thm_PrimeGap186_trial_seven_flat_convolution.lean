-- Prove2me | Theorems.hex_65.hex_5a.Thm_PrimeGap186_trial_seven_flat_convolution
-- name    : PrimeGap186.trial_seven_flat_convolution
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:33:54.842472+00:00
-- url     : https://prove2.me/theorems/655a3e94-73eb-569f-9a7c-1f236cf2f608
-- title:
--   Recovering an integer coefficient from seven flattened transforms on the 186 grid
-- statement:
--   For inputs of length 98264, compute seven residue outputs by flattened stages of length 262144 with the specified modular power tables, decoded by inverse scale constants and indexed by a mask in the reverse direction. A natural candidate at most the weighted mass matching all seven residues equals the true weighted convolution coefficient if the mass is below the product of the moduli.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_seven_flat_convolution (n : ℕ) (hn : n = 17) (m r v : ℕ) (hr : r < 98264) (w : Fin m → ℕ)
    (a b : Fin m → ℕ → ℕ) :
    let mass := ∑ e, w e * (∑ i ∈ Finset.range 98264, a e i) * (∑ j ∈ Finset.range 98264, b e j)
    let V := fun p x s u : ℕ =>
      let tbl : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (2^64%p) (fun _ z => z*x%p)
      let tw := fun i : ℕ => (s : ZMod p) * Nat.cast (tbl i)
      let itw := fun i : ℕ => tw ((2^32-i) &&& (2^18-1))
      let H := 2^(n+1)
      let stage := fun (d : ℕ) (op : ℕ → ZMod p → ZMod p → ZMod p × ZMod p) (a : ℕ → ZMod p) =>
        (List.range (H/2)).foldl (fun (z : ℕ → ZMod p) (k : ℕ) =>
          let p := 2*d*(k/d)+k%d
          let v := op (k%d) (z p) (z (p+d))
          fun i => if i = p then v.1 else if i = p+d then v.2 else z i) a
      let down : ℕ → (ℕ → ZMod p) → ℕ → ZMod p :=
        Nat.rec (motive := fun _ => (ℕ → ZMod p) → ℕ → ZMod p) (fun a => a)
          (fun n recu a => recu (stage (2^n)
            (fun j l r => (l+r,(l-r)*tw (j*(H/(2*2^n))))) a))
      let up : ℕ → (ℕ → ZMod p) → ℕ → ZMod p :=
        Nat.rec (motive := fun _ => (ℕ → ZMod p) → ℕ → ZMod p) (fun a => a)
          (fun n recu a => stage (2^n)
            (fun j l r => (l+r*itw (j*(H/(2*2^n))),l-r*itw (j*(H/(2*2^n))))) (recu a))
      let pad := fun v : ℕ → ℕ => fun j => if j < 98264 then (v j : ZMod p) else 0
      let spec := fun i => ∑ e, (w e : ZMod p) * (down (n+1) (pad (a e)) i * down (n+1) (pad (b e)) i)
      (u : ZMod p) * up (n+1) spec r
    mass < 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353 → v ≤ mass →
    (v : ZMod 2305843009211596801) = V 2305843009211596801 1847831112329951780 1441151331001171969 2305834213118574601 →
    (v : ZMod 2305843009210023937) = V 2305843009210023937 916529243161027967 1026819031411200003 2305834213117001743 →
    (v : ZMod 2305843009208713217) = V 2305843009208713217 1425140121688322610 984033417611317511 2305834213115691028 →
    (v : ZMod 2305843009202159617) = V 2305843009202159617 2059109982532564674 2161711191012212820 2305834213109137453 →
    (v : ZMod 2305843009200586753) = V 2305843009200586753 2080346631511228614 126079314727538810 2305834213107564595 →
    (v : ZMod 2305843009196916737) = V 2305843009196916737 1462658780448565432 288195191775428864 2305834213103894593 →
    (v : ZMod 2305843009195868161) = V 2305843009195868161 1349052654207561213 144075468214960435 2305834213102846021 →
    v = ∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) := by sorry

end PrimeGap186
