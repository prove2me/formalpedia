-- Prove2me | Theorems.hex_b5.hex_ac.Thm_GL2QFT_Circuits_shorDlog_gcdRecover_circuit
-- name    : GL2QFT.Circuits.shorDlog_gcdRecover_circuit
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T21:24:53.881019+00:00
-- url     : https://prove2.me/theorems/b5accb55-101a-4403-9b8a-614bf670a47e
-- title:
--   Uniform polynomial-size reversible extended-GCD discrete-log recovery circuit
-- statement:
--   Given uniformly polynomial-time computable group order $N(D)$, bit-width $W(D)$ with $1 \le N(D) < 2^{W(D)}$, and repetition count $M(D, k)$, a uniform polynomial-size Clifford+T circuit using polynomial ancilla width implements classical extended-GCD discrete-logarithm recovery.
--
--   Whenever $M(D, k)$ input pairs $(u_i, v_i) \in (\mathbb{Z}/N(D)\mathbb{Z})^2$ satisfy $v_i \equiv u_i d \pmod{N(D)}$ and $\gcd(N(D), u_1, \dots, u_M) = 1$, the circuit deterministically computes $d$ and XORs its $W(D)$-bit representation into the output register while restoring all ancilla qubits to $|0\rangle$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Lemma 6.8

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT QAlgorithms QAlgorithms.Complexity

namespace GL2QFT.Circuits

theorem shorDlog_gcdRecover_circuit
    {P : FieldData → Prop}
    (N W : FieldData → ℕ) (M : FieldData → ℕ → ℕ) [∀ D, NeZero (N D)]
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfM : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k, f (D.encData ++ encNat k) = encNat (M D k))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hMbnd : ∃ c : ℕ, ∀ D, P D → ∀ k, M D k ≤ c * (Nat.log 2 D.q + k + 2) ^ c) :
    ∃ (rec : ℕ → ℕ → List (ℕ × ℕ) → ℕ) (ancW : FieldData → ℕ → ℕ) (f : Str → Str) (c_anc c_len : ℕ),
      PolyTimeComputable f ∧
      (∀ D, P D → ∀ k, ancW D k ≤ c_anc * (Nat.log 2 D.q + k + 2) ^ c_anc) ∧
      (∀ N₀ W₀, [NeZero N₀] → 1 ≤ N₀ → N₀ < 2 ^ W₀ →
        ∀ (d : ZMod N₀) (uvs : List (ℕ × ℕ)),
          (∀ p ∈ uvs, p.1 < N₀ ∧ p.2 < N₀ ∧ (p.2 : ZMod N₀) = (p.1 : ZMod N₀) * d) →
          List.foldl Nat.gcd N₀ (uvs.map Prod.fst) = 1 →
          rec N₀ W₀ uvs = ZMod.val d) ∧
      (∀ N₀ W₀ uvs, rec N₀ W₀ uvs < 2 ^ W₀) ∧
      (∀ D, P D → ∀ k, ∃ c : List (Instr ((2 * M D k + 1) * W D + ancW D k)),
        f (D.encData ++ encNat k) = encNat ((2 * M D k + 1) * W D + ancW D k) ++ encLayer c ∧
        c.length ≤ c_len * (Nat.log 2 D.q + k + 2) ^ c_len ∧
        ∀ (q : Qubits ((2 * M D k + 1) * W D + ancW D k)),
          let totW := (2 * M D k + 1) * W D + ancW D k
          let readReg := fun (off : ℕ) =>
            ∑ j : Fin (W D), if h : off + j.val < totW then (if q ⟨off + j.val, h⟩ then 2 ^ j.val else 0) else 0
          (∀ (p : Fin totW), (2 * M D k + 1) * W D ≤ p.val → q p = false) →
          (∀ i : Fin (M D k), readReg (2 * i.val * W D) < N D ∧ readReg ((2 * i.val + 1) * W D) < N D) →
          act (circUnitary c) (ket q) =
            ket (fun p : Fin totW =>
              if h : 2 * M D k * W D ≤ p.val ∧ p.val < (2 * M D k + 1) * W D then
                let uvs := List.ofFn fun i : Fin (M D k) =>
                  (readReg (2 * i.val * W D), readReg ((2 * i.val + 1) * W D))
                xor (q p) (Nat.testBit (rec (N D) (W D) uvs) (p.val - 2 * M D k * W D))
              else q p)) := by sorry

end GL2QFT.Circuits
