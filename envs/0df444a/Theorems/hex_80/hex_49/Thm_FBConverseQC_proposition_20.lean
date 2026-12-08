-- Prove2me | Theorems.hex_80.hex_49.Thm_FBConverseQC_proposition_20
-- name    : FBConverseQC.proposition_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:32.559089+00:00
-- url     : https://prove2.me/theorems/80490791-35a0-54ec-bbf7-912257e3c44c
-- title:
--   Proposition 20: every code and source give a test $T_{\tilde AB}$ with $\Pr(\hat W=W)=\mathrm{Tr}\,T\,\mathcal E\rho_{\tilde AA}$ for all channels; local if unassisted
-- statement:
--   (a) For every entanglement-assisted code $Z$ (finite $A_E,B_E$, any shared state) of size $M$ and every source $S$, with average input $\rho_A$, there is a POVM element $0\le T_{\tilde AB}\le1$ such that for every operation $\mathcal E\in\mathrm{ops}(A\to B)$
--   $$\Pr(\hat W=W|\mathcal E,Z,S)=\mathrm{Tr}\,T_{\tilde AB}\,\mathcal E_{B|A}\rho_{\tilde AA}\qquad(52).$$
--   (b) If $Z$ is unassisted, $T_{\tilde AB}$ can be taken in $\mathbf T^{\mathbf L}(\tilde A{:}B)$.
--
--   Differences from the source:
--   - reading: "one can construct a test T ∈ T(Ã:B) such that, for all E" → ∃ T (a POVM element, i.e. T^ALL(Ã:B)), ∀ E CPTP; reason: the test is built from (Z, S) alone, before the channel is chosen; T(Ã:B) without superscript is the unrestricted test set
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Proposition 20, p. 6

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_8d.hex_8a.Def_FBConverseQC_Codes

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Proposition 20, pp. 6-7, Eq. (52): from any entanglement-assisted code `Z`
and source `S` with average input `ρ_A` one can construct a test `T_{ÃB} ∈ T(Ã:B)` (a POVM element)
such that `Pr(Ŵ = W | E, Z, S) = Tr T_{ÃB} E_{B|A} ρ_{ÃA}` for all `E ∈ ops(A → B)`; if `Z` is
unassisted, `T_{ÃB} ∈ T^L(Ã:B)`. -/
theorem proposition_20 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    (∀ (M : ℕ) (ae be : Type) [Fintype ae] [DecidableEq ae] [Fintype be] [DecidableEq be]
        (C : EACode a b ae be M) (S : Fin M → ℝ), IsSource S →
        ∃ T : Matrix (a × b) (a × b) ℂ, IsTest T ∧ ∀ E : QMap a b, IsCPTP E →
          C.successProb E S = (T * idTensor a E (purif (C.avgInput S))).trace.re) ∧
    (∀ (M : ℕ) (C : UCode a b M) (S : Fin M → ℝ), IsSource S →
        ∃ T ∈ testSet classL a b, ∀ E : QMap a b, IsCPTP E →
          C.successProb E S = (T * idTensor a E (purif (C.avgInput S))).trace.re) := by sorry

end FBConverseQC
