-- Prove2me | Theorems.hex_c8.hex_80.Thm_LownerHeinzCore_power_Icc_neg_one_zero_operatorAntitoneOn_Ioi
-- name    : LownerHeinzCore.power_Icc_neg_one_zero_operatorAntitoneOn_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:30.821831+00:00
-- url     : https://prove2.me/theorems/c880fe5f-0275-5578-960b-b3af95c94632
-- title:
--   Lowner Heinz Core: power Icc neg one zero operator Antitone On Ioi
-- statement:
--   Antitonicity of negative powers
--   (Carlen 2010, equivalent antitone form of Theorem 2.6, first clause; proof using Lemma 2.8, formula
--   (2.5))
--
--   For
--   $-1 \leq p \leq 0$, the function $x \mapsto x^p$ is operator monotone decreasing on
--   $(0,\infty)$.
--   \emph{Lean deviation}: stated as operator antitonicity on $(0,\infty)$ in the sense of
--   `OperatorAntitoneOn`, over a unital $C^*$-algebra rather than matrices.
--
--   This is the antitone
--   restatement of `power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi`.
--
--   Proof: Carlen (2010): this is just the decreasing-language reformulation of the first
--   clause of Theorem 2.6, whose proof uses (2.5) and Lemma 2.7 to show that $-A^p$ is a
--   positive weighted sum of shifted monotone reciprocals.
--   \emph{Lean deviation}: the formal proof is the wrapper
--   \texttt{operatorAntitoneOn\_iff\_operatorMonotoneOn\_neg} applied to
--   `power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi`; it introduces no new analytic argument.
--
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence restricted to the exponent
--   range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/NegPow.lean#L168-L172
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/NegPow.lean#L168-L172

import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐]

theorem LownerHeinzCore.power_Icc_neg_one_zero_operatorAntitoneOn_Ioi (p : ℝ)
    (hp : p ∈ Set.Icc (-1 : ℝ) 0) :
    OperatorAntitoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ p) := by sorry
