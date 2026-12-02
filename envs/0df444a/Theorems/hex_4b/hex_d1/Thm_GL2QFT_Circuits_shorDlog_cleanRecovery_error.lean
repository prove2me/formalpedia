-- Prove2me | Theorems.hex_4b.hex_d1.Thm_GL2QFT_Circuits_shorDlog_cleanRecovery_error
-- name    : GL2QFT.Circuits.shorDlog_cleanRecovery_error
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T14:42:35.594203+00:00
-- url     : https://prove2.me/theorems/4bd12b4c-4f65-5af6-b757-7e97fbbcdef6
-- title:
--   Dimension-independent norm error for coherent recovery
-- statement:
--   Let $U$ be a unitary work computation, let $f(x)$ be the desired answer, and suppose an orthogonal reference register preserves the input $x$. If the probability of reading an incorrect answer after $U$ on any encoded basis input is at most $\varepsilon^2/2$, then copying the answer, applying $U^\dagger$, and clearing the copied input gives a clean coherent implementation satisfying
--   $$\|C|\psi\rangle-|x,f(x),0\rangle_{\psi}\|_2\leq\varepsilon\|\psi\|_2.$$
--   This holds for every superposition, with no factor depending on the number of inputs. The native register code consists of the preserved input, answer, and cleared work register.
-- source:
--   Coherent amplified Shor reduction for the Quantum Fourier transform toolbox mission; arXiv:2608.28573, Section 6.4.1, and the platform theorem GL2QFT.Circuits.shorDlog_of_powMul.

import Definitions.hex_67.hex_2d.Def_GL2QFT_Circuits_ShorCleanRecovery
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL

theorem GL2QFT.Circuits.shorDlog_cleanRecovery_error
    {X : Type} [Fintype X] {m W w : ℕ} (cx : X→Qubits m) (hcx : Function.Injective cx)
    (u : EuclideanSpace ℂ (Qubits w) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits w)) (hw : W ≤ w)
    (f : X→Qubits W) (ε : ℝ) (hε : 0 ≤ ε)
    (hbad : ∀ x,2*badMass (readOut hw) (f x) (u (basis (padTo w (cx x)))) ≤ ε^2)
    (ψ : EuclideanSpace ℂ X) :
    ‖push (nativeCode cx) (ShorCleanSemanticsRL.controlled ψ (fun x=>clean u (readOut hw) (padTo w (cx x))))-
      embedVec (fun x=>padTo (m+(W+w)) (appendCode cx id (x,f x))) ψ‖ ≤ ε*‖ψ‖ := by sorry
