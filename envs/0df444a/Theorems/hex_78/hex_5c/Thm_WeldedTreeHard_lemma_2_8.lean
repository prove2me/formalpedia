-- Prove2me | Theorems.hex_78.hex_5c.Thm_WeldedTreeHard_lemma_2_8
-- name    : WeldedTreeHard.lemma_2_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:51.287538+00:00
-- url     : https://prove2.me/theorems/785c8150-fec0-5859-aff7-63e16e03ea80
-- title:
--   Lemma 2.8 — pC_xΠ^∉_x = P^+_xΠ^∉_x and pC_xΠ^∈_x = (1 + P^−_x − P^+_xP^−_x)Π^∈_x
-- statement:
--   For every choice of nonempty superposition sets $\Omega(I)\subseteq[N]\setminus\mathrm{Im}(I)$ ($x\notin\mathrm{Dom}(I)$) and the corresponding $pC_x$, $P^+_x$, $P^-_x=(P^+_x)^\dagger$: $pC_x\Pi^{\notin}_x=P^+_x\Pi^{\notin}_x$ and $pC_x\Pi^{\in}_x=(1+P^-_x-P^+_xP^-_x)\Pi^{\in}_x$.
--
--   Differences from the source:
--   - reading: "Fix some operator pC_x being applied in pC" → every choice of nonempty sets Ω(I) ⊆ [N] ∖ Im(I) defining pC_x; reason: the paragraph before the lemma (p. 10) allows any such Ω; Ω(I) = [N] ∖ Im(I) is cpO
--   - encoding: operators with the identity on an additional register A → operators on the database register; reason: tensoring with the identity preserves both identities
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 2.8, p. 10

import Mathlib
import Definitions.hex_f0.hex_86.Def_WeldedTreeHard_PermOracle

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 2.8** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 2.8, p. 10). Fix some operator `pC_x` being
applied in `pC`. Then `pC_x Π^∉_x = P^+_x Π^∉_x` and `pC_x Π^∈_x = (1 + P^−_x − P^+_x P^−_x) Π^∈_x`.

**Formalization Note.** As in the paragraph before the lemma (p. 10), `pC_x` uses in each block the
normalized uniform superposition over a nonempty set `Ω(I) ⊆ [N] \ Im(I)`; the lemma is stated for every
such choice `Ω` (with `Ω(I) = [N] \ Im(I)` it is the operator of `cpO`). The operators act on the
database register; the identity on the additional register is implicit. -/
theorem lemma_2_8 (N : ℕ) (Ω : InjDb N → Finset (Fin N)) (x : Fin N)
    (hΩ : ∀ I : InjDb N, I x = none → (Ω I).Nonempty ∧ ∀ y ∈ Ω I, I.symm y = none) :
    (pCOmega Ω x).comp (projNotIn x) = (insPlus Ω x).comp (projNotIn x) ∧
      (pCOmega Ω x).comp (projIn x) =
        (1 + insMinus Ω x - (insPlus Ω x).comp (insMinus Ω x)).comp (projIn x) := by sorry

end WeldedTreeHard
