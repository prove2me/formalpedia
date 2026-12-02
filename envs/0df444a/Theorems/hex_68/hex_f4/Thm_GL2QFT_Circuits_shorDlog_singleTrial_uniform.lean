-- Prove2me | Theorems.hex_68.hex_f4.Thm_GL2QFT_Circuits_shorDlog_singleTrial_uniform
-- name    : GL2QFT.Circuits.shorDlog_singleTrial_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T16:44:54.964588+00:00
-- url     : https://prove2.me/theorems/68f497a3-15ac-57d1-8cb2-fcec77fdae60
-- title:
--   Uniform coherent circuit for one cyclic discrete-logarithm Fourier trial
-- statement:
--   Fix an injective code for inputs $x$, an injectively encoded list of group powers, and an order $N$ representable on $W$ bits. Suppose uniform Clifford+T circuits implement $F_N$ and the oracle that retains $(x,a,b)$ and writes the group element with exponent $a+d(x)b$. From $|x,0,0\rangle$ there is a uniform circuit approximating the coherent isometry with amplitudes
--   $$|x\rangle\ \longmapsto\ \sum_{u,v,t} \frac1N\sum_b F_N(u,t-d(x)b)F_N(v,b)\,|x,u,v,\mathrm{label}(t)\rangle.$$
--   The statement bounds the operator error on the encoded subspace by $2^{-k}$ at polynomial circuit size and requires a polynomial-time circuit printer.
-- source:
--   Childs and van Dam, Quantum algorithms for algebraic problems, §IV.B.2, Algorithm 3 and equations (37)–(41), https://arxiv.org/pdf/0812.0380#page=10. The retained-label isometry and uniform circuit layout implement the trial used in Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, §6.4.1, proof of Lemma 6.8, https://arxiv.org/abs/2608.28573.

import Definitions.hex_88.hex_54.Def_GL2QFT_Circuits_CoherentFourierReadout

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling ShorCleanSemanticsRL ShorCleanCodesRL

theorem GL2QFT.Circuits.shorDlog_singleTrial_uniform
    {P : FieldData → Prop}
    {X : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, DecidableEq (X D)]
    {mX : FieldData → ℕ} (cx : ∀ D, X D → Qubits (mX D))
    (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (dlogMap : ∀ D, X D → ZMod (N D))
    (mulInv : ∀ D, ZMod (N D) → X D)
    (hInj : ∀ D, P D → Function.Injective (mulInv D))
    (hcx_inj : ∀ D, P D → Function.Injective (cx D))
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfmX : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (mX D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hmXbnd : ∃ c : ℕ, ∀ D, P D → mX D ≤ c * (Nat.log 2 D.q + 2) ^ c)

    (hqft : UniformlyImplementsOn P (fun D => zmodCode (W D) (N D))
      (fun D => zmodCode (W D) (N D)) (fun D => qftModMat (N D)))
    (hpow : UniformlyImplementsOn P
      (fun D => appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D))))
      (fun D => appendCode (appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))) (cx D))
      (fun D => permMat fun p : X D × (ZMod (N D) × ZMod (N D)) =>
        (p, mulInv D (p.2.1 + dlogMap D p.1 * p.2.2)))) :
    UniformlyImplementsOn P (fun D => trialIn (cx D) (W D) (N D))
      (fun D => trialOut (cx D) (W D) (N D) (fun t => cx D (mulInv D t)))
      (fun D => trialMat (fun x => trialAmp (dlogMap D x))) := by sorry
