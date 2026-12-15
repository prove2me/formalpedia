-- Prove2me | Theorems.hex_ad.hex_7b.Thm_QKD_GLLP_coinXFailure_coinCNOT_invariant
-- name    : QKD.GLLP.coinXFailure_coinCNOT_invariant
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:45:03.418457+00:00
-- url     : https://prove2.me/theorems/ad7bf3b9-4c5a-5eba-ba43-0d220282dd5c
-- title:
--   A CNOT into the coins preserves their X-basis statistics
-- statement:
--   Let $\tau$ be an operator on $n$ Alice--Bob pairs together with their $n$ virtual basis coins, and
--   let $g$ be any function from the pair register's basis labels to $n$-bit strings. Conjugate $\tau$
--   by the CNOT that maps the basis label $|w, c\rangle$ to $|w, c \oplus g(w)\rangle$ — the pair
--   register controls, the coins are the target — and take the coin marginal.
--
--   Then the resulting coin register has exactly the same $X$-basis statistics as the plain coin
--   marginal $\mathrm{Tr}_{\mathrm{pair}}\,\tau$: for every $\Delta$,
--   $$ \Pr\bigl[\,N_X \geq n\Delta\,\bigr]_{\text{shifted coins}}
--     \;=\; \Pr\bigl[\,N_X \geq n\Delta\,\bigr]_{\text{coins}} . $$
--
--   This is the Heisenberg statement that a CNOT leaves $X$ on its target alone, in the probability
--   form needed to feed the shifted register to a coin-concentration estimate. It holds for every
--   operator $\tau$, with no positivity or normalisation assumed, and for every $g$.
-- source:
--   arXiv:quant-ph/0212066v3 (Gottesman, Lo, Lutkenhaus and Preskill, 'Security of quantum key distribution with imperfect devices'), Section VII, eqs. (10)-(17), stated for the explicit matrices of this intake's definitions. The paper performs these basis changes in operator language in a single line; the formal statements and the proofs are supplied here.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open scoped Matrix ComplexConjugate BigOperators Kronecker ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section

namespace QKD.GLLP

theorem coinXFailure_coinCNOT_invariant {n : ℕ} (g : PairBits n → Qubits n)
    (tau : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (delta : ℝ) :
    coinXFailure (traceLeft (tau.submatrix
        (fun z : PairCoinBits n => (z.1, fun i => Bool.xor (z.2 i) (g z.1 i)))
        (fun z : PairCoinBits n => (z.1, fun i => Bool.xor (z.2 i) (g z.1 i))))) delta
      = coinXFailure (traceLeft tau) delta := by
  sorry

end QKD.GLLP
