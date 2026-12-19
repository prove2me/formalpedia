-- Prove2me | Theorems.hex_73.hex_10.Thm_PrimeGap186_trial_garner_convolution
-- name    : PrimeGap186.trial_garner_convolution
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:45:00.310757+00:00
-- url     : https://prove2.me/theorems/7310dc92-4826-5304-920c-f46271700daa
-- title:
--   Exact integer convolution from flattened transforms and Garner digits on the 186 grid
-- statement:
--   For nonnegative integer rows on 98264 cells with weighted mass below the product of the seven moduli, apply the length 262144 flattened transforms, scaled root tables, masked inverse lookups and mixed-radix digit updates. Every retained reconstructed integer equals its ordinary weighted convolution coefficient. No candidate integer, residue agreement or output bound is required as input.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_garner_convolution (n : ℕ) (hn : n = 17) (m r : ℕ) (hr : r < 98264) (w : Fin m → ℕ)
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
    let x0 := V 2305843009211596801 1847831112329951780 1441151331001171969 2305834213118574601 
    let x1 := V 2305843009210023937 916529243161027967 1026819031411200003 2305834213117001743 
    let x2 := V 2305843009208713217 1425140121688322610 984033417611317511 2305834213115691028 
    let x3 := V 2305843009202159617 2059109982532564674 2161711191012212820 2305834213109137453 
    let x4 := V 2305843009200586753 2080346631511228614 126079314727538810 2305834213107564595 
    let x5 := V 2305843009196916737 1462658780448565432 288195191775428864 2305834213103894593 
    let x6 := V 2305843009195868161 1349052654207561213 144075468214960435 2305834213102846021 
    let digit := fun (p : ℕ) (x : ZMod p) (L : List (ℕ × ℕ × ℕ)) =>
      (L.foldl (fun y e =>
        (y - (Nat.cast (if e.2.1 < p then e.2.1 else e.2.1-p) : ZMod p)) * (e.2.2 : ZMod p)) x).val
    let d0 := digit 2305843009211596801 x0 []
    let d1 := digit 2305843009210023937 x1 [(2305843009211596801,d0,2305841543194520238)]
    let d2 := digit 2305843009208713217 x2 [(2305843009211596801,d0,2305842209563893018), (2305843009210023937,d1,922335444464880849)]
    let d3 := digit 2305843009202159617 x3 [(2305843009211596801,d0,768614092064802590), (2305843009210023937,d1,922336910477763108), (2305843009208713217,d2,1567972894413747653)]
    let d4 := digit 2305843009200586753 x4 [(2305843009211596801,d0,988218223083750938), (2305843009210023937,d1,384306923864180510), (2305843009208713217,d2,1785168497571647094), (2305843009202159617,d3,2305841543185083060)]
    let d5 := digit 2305843009196916737 x5 [(2305843009211596801,d0,1317624419610862740), (2305843009210023937,d1,553402146285399574), (2305843009208713217,d2,1639710388849073632), (2305843009202159617,d3,1383505365713498935), (2305843009200586753,d4,658811660049617486)]
    let d6 := digit 2305843009195868161 x6 [(2305843009211596801,d0,2305842862594317792), (2305843009210023937,d1,1024818952307552106), (2305843009208713217,d2,1223508355979582654), (2305843009202159617,d3,1152921138094058158), (2305843009200586753,d4,768613847726788157), (2305843009196916737,d5,2305840810172612626)]
    let v := (((((((0*2305843009195868161+d6)*2305843009196916737+d5)*2305843009200586753+d4)*2305843009202159617+d3)*2305843009208713217+d2)*2305843009210023937+d1)*2305843009211596801+d0)
    mass < 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353 → 
    v = ∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) := by sorry

end PrimeGap186
