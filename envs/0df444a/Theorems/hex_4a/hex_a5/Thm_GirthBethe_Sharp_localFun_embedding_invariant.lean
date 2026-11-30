-- Prove2me | Theorems.hex_4a.hex_a5.Thm_GirthBethe_Sharp_localFun_embedding_invariant
-- name    : GirthBethe.Sharp.localFun_embedding_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:13:54.638344+00:00
-- url     : https://prove2.me/theorems/4aa56895-6093-5398-afe4-125403a22ce2
-- title:
--   Remark 2.9: $H,H_c,S,F,\Gamma$ are invariant under adjoining zero coordinates
-- statement:
--   Let $\iota,\kappa$ be finite index sets, let $f:\iota\hookrightarrow\kappa$ be an injection, and let $q\in\mathbb R^{\kappa}$ vanish outside the image of $f$. Then each of the local functionals of Definitions 2.1 and 2.8 and equation (3.6) takes the same value at $q\circ f$ and at $q$:
--
--   $$H(q\circ f)=H(q),\quad H_c(q\circ f)=H_c(q),\quad S(q\circ f)=S(q),\quad F(q\circ f)=F(q),\quad \Gamma(q\circ f)=\Gamma(q).$$
--
--   In words, inserting or deleting zero coordinates, and relabelling coordinates, changes none of these functionals. For $F$ this holds because a zero coordinate contributes nothing, does not change any suffix mass, and the relative order induced on the remaining coordinates is still uniform. This invariance lets one move between the law of a matched neighbour indexed by all of $R$ and the local marginal vector indexed by the edges at a vertex.
-- source:
--   Dong–Jain, Optimal girth-dependent bounds for the Bethe approximation of the permanent, STOC 2027 submission #705, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/705.pdf, p. 8, Remark 2.9

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals

open Finset
namespace GirthBethe.Sharp

/-- Remark 2.9: `H`, `Hc`, `S`, `F` and `Γ` are unchanged by adjoining zero coordinates (and by reindexing): if `f : ι ↪ κ` and `q : κ → ℝ` vanishes off the range of `f`, then each functional takes the same value at `q ∘ f` and at `q`. -/
theorem localFun_embedding_invariant {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (f : ι ↪ κ) (q : κ → ℝ) (hq : ∀ x, x ∉ Set.range f → q x = 0) :
    shannon (q ∘ f) = shannon q ∧ compEntropy (q ∘ f) = compEntropy q ∧
      localBethe (q ∘ f) = localBethe q ∧ anariRezaei (q ∘ f) = anariRezaei q ∧
      gammaFun (q ∘ f) = gammaFun q := by sorry

end GirthBethe.Sharp
