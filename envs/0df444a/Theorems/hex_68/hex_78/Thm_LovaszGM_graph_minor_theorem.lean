-- Prove2me | Theorems.hex_68.hex_78.Thm_LovaszGM_graph_minor_theorem
-- name    : LovaszGM.graph_minor_theorem
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T10:51:19.598198+00:00
-- url     : https://prove2.me/theorems/68783d50-d27b-5eca-8a76-51fa5288e924
-- title:
--   GOAL (known): the Graph Minor Theorem — every minor-closed class of finite graphs is characterized by a finite family of excluded minors
-- statement:
--   # GOAL — the Graph Minor Theorem (Wagner's conjecture)
--
--   **Statement.**
--   `LovaszGM.graph_minor_theorem : ∀ K : Set (SimpleGraph ℕ), FiniteSupport K → MinorClosed K → ∃ ℱ : Set (SimpleGraph ℕ), ℱ.Finite ∧ ExcludedMinorCharacterization ℱ K`
--
--   Verbatim (Lovász §3.2, Theorem 4):
--
--   > "Every minor-closed class of graphs can be characterized by a finite family of
--   > excluded minors."
--
--   Abstract:
--
--   > "If a class of graphs is minor-closed (i.e., it is closed under deleting and
--   > contracting edges), then it can be characterized by a finite number of excluded
--   > minors."
--
--   The quantification is over classes of *finite* graphs (`FiniteSupport K`), modeled as
--   subclasses of `SimpleGraph ℕ`; the excluded-minor family `ℱ` is finite as a set of
--   `SimpleGraph ℕ`s.
--
--   **Proof status (known).**  Conjectured by Klaus Wagner (published 1970 in a textbook
--   [36]) as a far-reaching generalization of Kuratowski's theorem, and proved by Neil
--   Robertson and Paul Seymour across the *Graph Minors* series of papers (with Thomas
--   joining later); "the final version of the paper in which the proof is completed has
--   just been finished" (Lovász, 2006).  The proof rests on the Structure Theorem
--   (Theorem 10 of the survey): every graph in $\mathcal{K}_H$ (no $H$ minor) can be
--   approximately built by clique-sums from graphs almost embeddable in a fixed surface —
--   "If a minor-closed class of graphs does not contain all graphs, then every graph in it
--   is glued together in a tree-like fashion from graphs that can almost be embedded in a
--   fixed surface" — plus a well-quasi-ordering argument (section 6.2 of the survey)
--   combining tree-width bounds (Theorem 9) with the surface case (Corollary 6), the
--   latter itself requiring an extension to hypergraphs embedded in a surface to handle
--   the "fringes".
--
--   In this mission the GOAL is the engine: milestone 4 instantiates it to surfaces
--   (Corollary 6), milestone 3 reformulates it as well-quasi-ordering, and milestone 5
--   extracts the unique minimal excluded list and its finiteness.
-- source:
--   Lovász 2006, §3.2, Theorem 4: "Every minor-closed class of graphs can be characterized by a finite family of excluded minors" — Wagner's conjecture, proved by Robertson and Seymour (Graph Minors series, 1977-2004)

import Definitions.hex_e0.hex_4e.Def_graph_minor_core

/-!
# GOAL (known): the Graph Minor Theorem (Wagner's conjecture, Robertson–Seymour 1977–2004)

Lovász §3.2, Theorem 4: "Every minor-closed class of graphs can be characterized by a
finite family of excluded minors."  Abstract: "If a class of graphs is minor-closed
(i.e., it is closed under deleting and contracting edges), then it can be
characterized by a finite number of excluded minors."

The class quantification is over classes of *finite* graphs (`FiniteSupport`),
modeled as subclasses of `SimpleGraph ℕ` (see the definition bundle for the labeling
convention).  The excluded-minor family `ℱ` is finite as a set of `SimpleGraph ℕ`s.
This is the statement proved by Robertson and Seymour across the Graph Minors series
of papers (final paper completed 2004); in the survey it is the theorem from which
Corollary 6, Theorem 9 and Theorem 11 flow.
-/

namespace LovaszGM

/-- **Theorem 4 (Graph Minor Theorem).**  Every minor-closed class of finite graphs
admits a finite family of excluded minors characterizing it. -/
theorem graph_minor_theorem :
    ∀ K : Set (SimpleGraph ℕ), FiniteSupport K → MinorClosed K →
      ∃ ℱ : Set (SimpleGraph ℕ), ℱ.Finite ∧ ExcludedMinorCharacterization ℱ K := by
  sorry

end LovaszGM
