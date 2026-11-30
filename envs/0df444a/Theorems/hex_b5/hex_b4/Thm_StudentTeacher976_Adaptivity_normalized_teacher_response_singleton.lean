-- Prove2me | Theorems.hex_b5.hex_b4.Thm_StudentTeacher976_Adaptivity_normalized_teacher_response_singleton
-- name    : StudentTeacher976.Adaptivity.normalized_teacher_response_singleton
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:36:08.558671+00:00
-- url     : https://prove2.me/theorems/b5b4b59a-b08c-47d5-acc2-fb1b82ed69ab
-- title:
--   The fixed teacher sees one normalized guess exactly as the full batch
-- statement:
--   Let $W$ be a witness presentation and $f$ a tuple student. Fix an input tuple $X$, a round $t$, and a reply history $H$. Assume every current raw candidate tuple has the same coordinate count as $X$. If $Y$ is any member of the normalized current batch, then the source's fixed teacher gives exactly the same response to that singleton as to the whole batch:
--
--   $$
--   \operatorname{Teacher}_W\bigl(X,\operatorname{normalize}_W(f)(X,t,H)\bigr)
--   =
--   \operatorname{Teacher}_W(X,[Y]).
--   $$
--
--   The equality includes the terminal response and, in the nonterminal case, the selected minimum index, its least witness, and the zero fillers. It is an equality of the full optional reply, not just an equivalence of terminality.
--
--   The history may be arbitrary. No computational, student-winning or hardness assumption is needed. The assertion concerns one fixed normalized batch: it does not assert a reduction between arbitrary student programs or a normalization of an unrelated faithful refutation predicate.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, source normalization and the fixed teacher selecting the minimum positive coordinate not witnessed by any current query. Derived exact-response form of the common-witness-pool observation; not an arbitrary-presentation or whole-run query-reduction claim.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.normalized_teacher_response_singleton {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ V∈f X t H,V.length=X.length)
    (Y : List Word) (hY : Y∈normalize W f X t H) :
    teacher W X (normalize W f X t H)=teacher W X [Y] := by sorry
