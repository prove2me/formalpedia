-- Prove2me | Theorems.hex_71.hex_25.Thm_CityFHE_lev_correct
-- name    : CityFHE.lev_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:24:32.89743+00:00
-- url     : https://prove2.me/theorems/7125b695-5232-5492-bf2c-4f445aec8f4c
-- title:
--   Leveled FHE correctness
-- statement:
--   Let $E$ satisfy $\mathsf{DecCircOK}$ and fix key coins of $\mathsf{lev}(E,L)$, i.e. independent key pairs $(\mathsf{pk}_j,\mathsf{sk}_j)_{j=0}^{L}$ with $\mathrm{evk}_j=\mathrm{Enc}_{\mathsf{pk}_{j+1}}(\mathsf{sk}_j)$. Assume the key pairs $1,\dots,L$ are bootstrappable ($\mathsf{EvalOK}$).
--
--   Then for every $d\le L$, every layered NAND circuit $C$ of depth $d$ on $n$ inputs, every $x\in\{0,1\}^n$ and all ciphertexts $c_1,\dots,c_n$ with $\mathsf{dec}(\mathsf{sk}_0,c_i)=x_i$,
--   $$\mathsf{dec}\bigl(\mathsf{sk}_d,\ \mathsf{levEval}(\mathsf{pk},C,\vec c)\bigr)=C(x).$$
-- source:
--   C. Gentry, Fully Homomorphic Encryption Using Ideal Lattices, STOC 2009, https://doi.org/10.1145/1536414.1536440 (bootstrappable encryption); C. Gentry, A Fully Homomorphic Encryption Scheme, PhD thesis, Stanford 2009, https://crypto.stanford.edu/craig/craig-thesis.pdf (Chapter 4, bootstrappable encryption)

import Definitions.hex_8d.hex_13.Def_CityFHE

namespace CityFHE

/-- **Leveled correctness.** If `decC` computes decryption and key pairs `1, …, L` are
bootstrappable, then for every `d ≤ L`, evaluating a layered NAND circuit of depth `d` on
ciphertexts under `pk_0` yields a ciphertext that decrypts under `sk_d` to the circuit's
value. -/
theorem lev_correct (E : HE) (L : ℕ) (hD : DecCircOK E) (k : (lev E L).KC)
    (hE : ∀ j : Fin L, EvalOK E (k.1 j.succ)) {n d : ℕ} (hd : d ≤ L) (C : LCirc n d)
    (c : Fin n → E.CT) (x : Fin n → Bool)
    (hc : ∀ i, E.dec (E.keygen (k.1 0)).2 (c i) = x i) :
    E.dec (E.keygen (k.1 ⟨d, by omega⟩)).2 (levEval E ((lev E L).pk k) C c) = C.eval x := by
  sorry

end CityFHE
