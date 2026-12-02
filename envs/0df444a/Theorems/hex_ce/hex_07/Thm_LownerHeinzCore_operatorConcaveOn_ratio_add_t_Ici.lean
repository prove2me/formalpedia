-- Prove2me | Theorems.hex_ce.hex_07.Thm_LownerHeinzCore_operatorConcaveOn_ratio_add_t_Ici
-- name    : LownerHeinzCore.operatorConcaveOn_ratio_add_t_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:58.958958+00:00
-- url     : https://prove2.me/theorems/ce07d102-2ccd-5584-b908-d68aea1196d3
-- title:
--   Lowner Heinz Core: operator Concave On ratio add t Ici
-- statement:
--   Concavity of the shifted ratio
--   (Carlen 2010, proof of Theorem 2.6, Lemma 2.7 and the integrand of Lemma 2.8, formula (2.6))
--
--   The integrand
--   $A \mapsto \frac{1}{t}-\frac{1}{t+A}$ is operator concave, by Lemma 2.7 applied to the
--   shifted reciprocal. Equivalently, up to the positive scalar factor $1/t$, this is the map
--   $A \mapsto A/(t+A)=I-t(t+A)^{-1}$.
--   The ratio function itself is not stated as an independent proposition in the source.
--   \emph{Lean deviation}: this node states the equivalent ratio form:
--   for every $t>0$, $x \mapsto x/(x+t)$ is operator concave on $[0,\infty)$ in the sense of
--   `OperatorConcaveOn`.
--
--   Proof: Carlen (2010): Lemma 2.7 says $A \mapsto (t+A)^{-1}$ is operator convex after
--   translation, hence $A \mapsto -t(t+A)^{-1}$ is operator concave for $t>0$; adding the
--   constant $I$ gives the concavity of $A \mapsto A/(t+A)$.
--   \emph{Lean deviation}: the formal proof expands `OperatorConcaveOn`, rewrites
--   $-x/(x+t)$ as a constant plus a positive multiple of $1/(x+t)$ under continuous functional
--   calculus, and uses `operatorConvexOn_one_div_add_t_Ici`.
--
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence restricted to the exponent
--   range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L123-L177
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L123-L177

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

theorem LownerHeinzCore.operatorConcaveOn_ratio_add_t_Ici :
  ∀ t : ℝ, 0 < t →
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x / (x + t)) := by sorry
