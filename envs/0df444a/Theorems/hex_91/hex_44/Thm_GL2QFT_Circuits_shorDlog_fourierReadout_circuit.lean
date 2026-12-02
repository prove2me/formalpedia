-- Prove2me | Theorems.hex_91.hex_44.Thm_GL2QFT_Circuits_shorDlog_fourierReadout_circuit
-- name    : GL2QFT.Circuits.shorDlog_fourierReadout_circuit
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T16:09:39.265338+00:00
-- url     : https://prove2.me/theorems/914483d7-2c29-5b49-82d3-a284c8fe2ab1
-- title:
--   Uniform repeated cyclic Fourier sampling with reversible classical readout
-- statement:
--   Let $D$ describe a promised cyclic-group instance of order $N$, with an injective representation for group elements and distinct labels for the powers of its generator. Let $W$ be the residue width and let $k\geq0$ be a precision parameter. The order and register widths are uniformly computable, the widths are polynomial in $\log q$, and the repetition count $M(D,k)$ is uniformly computable and polynomial in $\log q+k$.
--
--   Suppose uniform circuit families implement the cyclic Fourier transform and the power-product oracle that keeps $(x,a,b)$ and writes the group element with exponent $a+d(x)b$. Supply any uniformly printed polynomial-size clean reversible XOR decoder $R$ of $M(D,k)$ frequency pairs. There is a uniformly printed Clifford+T circuit of polynomial size, with a work register wide enough for the native input and for the answer, and with an isometry equal to its circuit action. For each basis input $x$ and each $W$-bit answer word $s$, its first $W$ output bits obey
--
--   $$
--   \left|\Pr_{\rm circuit}[\mathrm{out}\ne s]-\Pr_{\rm ideal}[R\ne s]\right|\leq 4^{-(k+1)}.
--   $$
--
--   The ideal probability is evaluated directly from the product of $M(D,k)$ exact two-register Fourier measurement laws. This comparison lets the same circuit construction serve different classical postprocessing algorithms.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, §6.4.1, proof of Lemma 6.8, https://arxiv.org/abs/2608.28573. Circuit-realization subproblem for Childs and van Dam, Quantum algorithms for algebraic problems, §IV.B.2, Algorithm 3, steps 3–7 and equations (37)–(41), https://arxiv.org/pdf/0812.0380#page=10. The arbitrary reversible readout, explicit event tolerance, and native register layout specialize the algorithm to the mission circuit model.

import Definitions.hex_80.hex_cd.Def_GL2QFT_Circuits_ShorFourierSampling
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL

open GL2QFT.Circuits.ShorSampling

theorem GL2QFT.Circuits.shorDlog_fourierReadout_circuit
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
    (M : FieldData → ℕ → ℕ)
    (hfM : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
      f (D.encData ++ encNat k) = encNat (M D k))
    (hMbnd : ∃ c : ℕ, ∀ D, P D → ∀ k, M D k ≤ c * (Nat.log 2 D.q + k + 2) ^ c)
    (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ)
    (hdecode : HasDecoder P N W M decode)
    (hqft : UniformlyImplementsOn P (fun D => zmodCode (W D) (N D))
      (fun D => zmodCode (W D) (N D)) (fun D => qftModMat (N D)))
    (hpow : UniformlyImplementsOn P
      (fun D => appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D))))
      (fun D => appendCode (appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))) (cx D))
      (fun D => permMat fun p : X D × (ZMod (N D) × ZMod (N D)) =>
        (p, mulInv D (p.2.1 + dlogMap D p.1 * p.2.2)))) :
    ∃ (w : FieldData→ℕ→ℕ) (c : ∀ D k,List (Instr (w D k)))
      (u : ∀ D k,EuclideanSpace ℂ (Qubits (w D k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits (w D k)))
      (hw : ∀ D,P D→∀ k,mX D ≤ w D k ∧ W D ≤ w D k),
      (∀ D,P D→∀ k v,u D k v=act (circUnitary (c D k)) v) ∧
      (∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→∀ k,
        f (D.encData++encNat k)=encNat (w D k)++encLayer (c D k)) ∧
      (∃ a : ℕ,∀ D,P D→∀ k,(c D k).length ≤ a*(Nat.log 2 D.q+k+2)^a) ∧
      (∀ D (hD : P D) (k : ℕ) (x : X D) (answer : Qubits (W D)),
        |badMass (readOut (hw D hD k).2) answer
          (u D k (basis (padTo (w D k) (cx D x)))) -
          idealBad (M D k) (W D) (dlogMap D x) decode answer| ≤ ((1/2 : ℝ)^(k+1))^2) := by sorry
