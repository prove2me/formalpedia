-- Prove2me | Theorems.hex_7a.hex_11.Thm_LownerHeinzCore_ratio_add_t_operatorMonotoneOn_Ici
-- name    : LownerHeinzCore.ratio_add_t_operatorMonotoneOn_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:58.369649+00:00
-- url     : https://prove2.me/theorems/7a11b2b0-cf28-5b62-a010-1b79bada73f4
-- title:
--   Lowner Heinz Core: ratio add t operator Monotone On Ici
-- statement:
--   Monotonicity of the shifted ratio
--   (Carlen 2010, proof of Theorem 2.6, Lemma 2.7 and the integrand of Lemma 2.8, formula (2.6))
--
--   The integrand
--   $A \mapsto \frac{1}{t}-\frac{1}{t+A}$ is operator monotone, by Lemma 2.7 applied to the
--   shifted reciprocal. Equivalently, up to the positive scalar factor $1/t$, this is the map
--   $A \mapsto A/(t+A)=I-t(t+A)^{-1}$.
--   The ratio function itself is not stated as an independent proposition in the source.
--   \emph{Lean deviation}: this node states the equivalent ratio form:
--   for every $t>0$, $x \mapsto x/(x+t)$ is operator monotone on $[0,\infty)$ in the sense of
--   `OperatorMonotoneOn`.
--
--   Proof: Carlen (2010): since $A \mapsto -(t+A)^{-1}$ is operator monotone by Lemma 2.7
--   after shifting, adding the constant $1/t$ and multiplying by the positive scalar $t$ gives
--   the monotonicity of $A \mapsto A/(t+A)$.
--   \emph{Lean deviation}: the formal proof rewrites the functional calculus identity
--   $x/(x+t)=1-t/(x+t)$ and combines scalar order with
--   `one_div_add_t_operatorAntitoneOn_Ici`; it does not use the integral formula itself.
--
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6 / Lemma 2.7. Correspondence restricted to
--   the exponent range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L53-L89
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L53-L89

import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)] [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.ratio_add_t_operatorMonotoneOn_Ici :
  ∀ t : ℝ, 0 < t →
    OperatorMonotoneOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x / (x + t)) := by sorry
