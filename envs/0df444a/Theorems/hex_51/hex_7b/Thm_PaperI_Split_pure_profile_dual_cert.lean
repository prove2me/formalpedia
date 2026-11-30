-- Prove2me | Theorems.hex_51.hex_7b.Thm_PaperI_Split_pure_profile_dual_cert
-- name    : PaperI.Split.pure_profile_dual_cert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:35.403989+00:00
-- url     : https://prove2.me/theorems/517b94d6-1e94-50e4-be48-0d052d44a86d
-- title:
--   Split: pure profile dual cert
-- statement:
--   The Split construction uses the pure profile dual cert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L715-L837
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L715-L837

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.pure_profile_dual_cert (S : Finset (Fin G.p)) (hS : S ∈ Profiles G) :
    ∃ (y : CliqueTri G → ℝ) (w : CliqueEdge G → ℝ),
      (∀ t, 0 ≤ y t) ∧ (∀ e, 0 ≤ w e) ∧
      (∀ e : CliqueEdge G,
        (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), y t)
          ≤ (1 - kappaS G S e) + w e) ∧
      ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2 ≤ (∑ t, y t) - (∑ e, w e) := by sorry
