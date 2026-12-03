-- Prove2me | Theorems.hex_be.hex_64.Thm_GL2QFT_Circuits_shorDlog_boundedError_of_powMul
-- name    : GL2QFT.Circuits.shorDlog_boundedError_of_powMul
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T14:42:35.618279+00:00
-- url     : https://prove2.me/theorems/be644358-65e4-5cdb-8e36-bed709a30c1f
-- title:
--   Bounded-error Shor recovery from a cyclic power-product oracle
-- statement:
--   Under the cyclic-group encoding, inverse-map, uniform parameter and power-product hypotheses of the generic Shor reduction, there are uniformly generated polynomial-size Clifford+T circuits computing the discrete logarithm into a designated answer word. For every encoded basis input $x$ and precision parameter $k$, the failure probability is at most
--   $$\tfrac12\,4^{-k}.$$
--   The work computation may retain garbage and overwrite its input copy. Its circuit is accompanied by its exact unitary action. This is the ordinary amplified bounded-error recovery step; clean coherent output is obtained separately by the compute-copy-uncompute assembly and its norm-error theorem.
-- source:
--   Coherent amplified Shor reduction for the Quantum Fourier transform toolbox mission; arXiv:2608.28573, Section 6.4.1, and the platform theorem GL2QFT.Circuits.shorDlog_of_powMul.

import Definitions.hex_67.hex_2d.Def_GL2QFT_Circuits_ShorCleanRecovery
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL

theorem GL2QFT.Circuits.shorDlog_boundedError_of_powMul
    {P : FieldData → Prop}
    {X : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, DecidableEq (X D)]
    {mX : FieldData → ℕ} (cx : ∀ D, X D → Qubits (mX D))
    (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (dlogMap : ∀ D, X D → ZMod (N D))
    (mulInv : ∀ D, ZMod (N D) → X D)
    (hInj : ∀ D, P D → Function.Injective (mulInv D))
    (hInv : ∀ D, P D → ∀ x : X D, mulInv D (dlogMap D x) = x)
    (hcx_inj : ∀ D, P D → Function.Injective (cx D))
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfmX : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (mX D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hmXbnd : ∃ c : ℕ, ∀ D, P D → mX D ≤ c * (Nat.log 2 D.q + 2) ^ c)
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
      (∀ D (hD : P D) (k : ℕ) (x : X D),
        2*badMass (readOut (hw D hD k).2) (zmodCode (W D) (N D) (dlogMap D x))
          (u D k (basis (padTo (w D k) (cx D x)))) ≤ ((1/2 : ℝ)^k)^2) := by sorry
