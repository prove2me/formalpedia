-- Prove2me | Theorems.hex_70.hex_b7.Thm_QAdvOpNorm_corollary_3_6
-- name    : QAdvOpNorm.corollary_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:01.343901+00:00
-- url     : https://prove2.me/theorems/70b72df1-f483-5304-9ade-49b2bb623e94
-- title:
--   Corollary 3.6: Adv^QAI_G(S, T) ≤ √2 sup_A ‖Π_{≤P} M_{E_A} Π_{≤P}‖_op with P = 2S(T_Sample + T + T_Verify)
-- statement:
--   Let $G$ be a game in the QROM or QRPM. For integers $S,T\ge0$ let $P:=2S(T_{\mathrm{Sample}}+T+T_{\mathrm{Verify}})$. Then $\mathrm{Adv}^{QAI}_G(S,T)\le\sqrt2\sup_A\|\Pi_{\le P}M_{E_A}\Pi_{\le P}\|_{op}$, the supremum over all online algorithms making at most $T$ queries through Query$^H$ and their input-register choices, $\Pi_{\le P}$ the projector onto the model's database hierarchy.
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: Λ = Σ_{j=1}^{N} jΠ_{=j} (functions), Λ^perm = Σ_{j=1}^{N−1} jΠ^perm_{=j} → BaseModel.Lam = Σ_{j=0}^{N} j Π_{=j}; reason: the j = 0 term vanishes and Π^perm_{=N} = 0 because L^perm_{N−1} is the whole space; same operator
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Corollary 3.6, p. 19

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Corollary 3.6 (QAI security from database-size-restricted operator bounds;
arXiv:2609.37467v1, p. 19). Let `G` be a game in the QROM or QRPM. For integers `S, T ≥ 0`, let
`P := 2S(T_Sample + T + T_Verify)`. Then `Adv^QAI_G(S, T) ≤ √2 sup_A ‖Π_{≤P} M_{E_A} Π_{≤P}‖_op`,
the supremum over all online algorithms making at most `T` queries through `Query^H` and their
input-register choices, `Π_{≤P}` the projector onto the model's database hierarchy. -/
theorem corollary_3_6 (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (S T : ℕ) :
    advQAI G S T ≤ Real.sqrt 2 * opSup Ω G (2 * S * (G.TS + T + G.TV)) T := by sorry

end QAdvOpNorm
