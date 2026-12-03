-- Prove2me | Theorems.hex_c3.hex_53.Thm_GL2QFT_Circuits_shorDlog_cleanRecovery_compile
-- name    : GL2QFT.Circuits.shorDlog_cleanRecovery_compile
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T14:42:35.575202+00:00
-- url     : https://prove2.me/theorems/c3531071-e1aa-55cd-a313-421d36155337
-- title:
--   Uniform circuit assembly for coherent compute-copy-uncompute
-- statement:
--   A uniformly generated polynomial-size Clifford+T computation can be assembled uniformly into a coherent compute-copy-uncompute circuit. The circuit copies the input to work space, runs the computation, copies its designated answer word, runs its exact adjoint, and clears the copied input. Its exact action is the published clean-recovery map with a preserved reference register. The total width is
--   $$m_X(D)+W(D)+w(D,k),$$
--   and the circuit size remains polynomial in $\log q+k$. This assembly statement concerns gate action, register layout and printing; no success-probability estimate is assumed.
-- source:
--   Coherent amplified Shor reduction for the Quantum Fourier transform toolbox mission; arXiv:2608.28573, Section 6.4.1, and the platform theorem GL2QFT.Circuits.shorDlog_of_powMul.

import Definitions.hex_67.hex_2d.Def_GL2QFT_Circuits_ShorCleanRecovery
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL

theorem GL2QFT.Circuits.shorDlog_cleanRecovery_compile
    {P : FieldData→Prop} {X : FieldData→Type} [∀ D,Fintype (X D)]
    {mX W : FieldData→ℕ} (cx : ∀ D,X D→Qubits (mX D))
    (hcx : ∀ D,P D→Function.Injective (cx D))
    (hfW : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→f D.encData=encNat (W D))
    (hfmX : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→f D.encData=encNat (mX D))
    (hWbnd : ∃ c : ℕ,∀ D,P D→W D ≤ c*(Nat.log 2 D.q+2)^c)
    (hmXbnd : ∃ c : ℕ,∀ D,P D→mX D ≤ c*(Nat.log 2 D.q+2)^c)
    (w : FieldData→ℕ→ℕ) (c : ∀ D k,List (Instr (w D k)))
    (u : ∀ D k,EuclideanSpace ℂ (Qubits (w D k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits (w D k)))
    (hw : ∀ D,P D→∀ k,mX D ≤ w D k ∧ W D ≤ w D k)
    (hu : ∀ D,P D→∀ k v,u D k v=act (circUnitary (c D k)) v)
    (hf : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→∀ k,
      f (D.encData++encNat k)=encNat (w D k)++encLayer (c D k))
    (hlen : ∃ a : ℕ,∀ D,P D→∀ k,(c D k).length ≤ a*(Nat.log 2 D.q+k+2)^a) :
    ∃ (C : ∀ D k,List (Instr (mX D+(W D+w D k)))) (f : Str→Str) (a : ℕ),
      PolyTimeComputable f ∧
      (∀ D,P D→∀ k,f (D.encData++encNat k)=encNat (mX D+(W D+w D k))++encLayer (C D k)) ∧
      (∀ D,P D→∀ k,(C D k).length ≤ a*(Nat.log 2 D.q+k+2)^a) ∧
      (∀ D (hD : P D) (k : ℕ) (ψ : EuclideanSpace ℂ (X D)),
        act (circUnitary (C D k)) (embedVec (fun x=>padTo (mX D+(W D+w D k)) (cx D x)) ψ)=
          push (nativeCode (cx D)) (ShorCleanSemanticsRL.controlled ψ
            (fun x=>clean (u D k) (readOut (hw D hD k).2) (padTo (w D k) (cx D x))))) := by sorry
