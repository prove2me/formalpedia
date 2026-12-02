-- Prove2me | Theorems.hex_74.hex_b1.Thm_LownerHeinzCore_log_operatorMonotoneOn_Ioi
-- name    : LownerHeinzCore.log_operatorMonotoneOn_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:43.30489+00:00
-- url     : https://prove2.me/theorems/74b16fbb-f3ef-56f2-a634-969809deeac5
-- title:
--   Lowner Heinz Core: log operator Monotone On Ioi
-- statement:
--   Logarithm operator monotonicity
--   (Carlen 2010, Theorem 2.6, final clause; proof using the first limit in formula (2.8))
--
--   The function
--   $f(t)=\log(t)$ is operator monotone on $(0,\infty)$.
--   \emph{Lean deviation}: stated as $x \mapsto \log x$ operator monotone on
--   $(0,\infty)$ in the sense of `OperatorMonotoneOn`, over a fixed unital
--   $C^*$-algebra rather than matrices.
--
--   Proof: Let $B\le A$ be self-adjoint elements whose spectra are contained in
--   $(0,\infty)$.  For every $0<p<1$, `power_Icc_zero_one_operatorMonotoneOn_Ici` applies on
--   $[0,\infty)$ after restricting the two spectra from $(0,\infty)$ to $[0,\infty)$, giving
--   $B^p\le A^p$ by continuous functional calculus.  Subtracting $I$ and multiplying by the
--   positive scalar $p^{-1}$ preserves the order, so
--   \[
--     p^{-1}(B^p-I)\le p^{-1}(A^p-I).
--   \]
--   The algebraic form of these two sides is exactly the continuous functional calculus of
--   $x\mapsto p^{-1}(x^p-1)$.  By `tendsto_cfcR_rpow_sub_one_log`, these two approximants converge
--   respectively to $\log(B)$ and $\log(A)$ as $p\downarrow0$.  Since the order relation in a
--   $C^*$-algebra is closed, passing to the limit gives $\log(B)\le\log(A)$, which is precisely
--   operator monotonicity on $(0,\infty)$.
--
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence to the logarithm result
--   using the normalized limit of powers.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Log.lean#L174-L230
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Log.lean#L174-L230

import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.log_operatorMonotoneOn_Ioi :
    OperatorMonotoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ Real.log x) := by sorry
