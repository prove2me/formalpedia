-- Prove2me | Theorems.hex_bb.hex_35.Thm_MindUploadTheory_upload_needs_distinguishable_states
-- name    : MindUploadTheory.upload_needs_distinguishable_states
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:24:52.628156+00:00
-- url     : https://prove2.me/theorems/bb355ceb-69e4-5476-928f-b11bcea23737
-- title:
--   An emulation needs at least as many states as there are distinguishable histories
-- statement:
--   Let $(S,\delta,\lambda,s_0)$ be a deterministic system with transition map $\delta : S \times I \to S$, output map $\lambda : S \to O$ and start state $s_0$, and write $\delta^*(s,w)$ for the state reached after reading the word $w$. Let $(S',\delta',\lambda',s_0')$ be a system with finitely many states that emulates it:
--
--   $$\lambda'(\delta'^*(s_0',w)) = \lambda(\delta^*(s_0,w)) \quad \text{for every word } w.$$
--
--   Let $D$ be a finite set of words that are pairwise distinguishable: for any two different words $u, v \in D$ there is a continuation $w$ with $\lambda(\delta^*(s_0,uw)) \ne \lambda(\delta^*(s_0,vw))$. Then
--
--   $$|D| \le |S'|.$$
--
--   This is the lower-bound half of Myhill–Nerode theory. In the information pillar of the mind-upload.com program it says that any emulation must hold at least as many distinct internal states as there are behaviourally distinct histories of the original.
--
--   **Formalization Note** The emulating state type carries a `Fintype` instance and $|S'|$ is `Fintype.card S'`; words are `List I` and $uw$ is `u ++ w`.
-- source:
--   mind-upload.com, Theoretical Research project page, section 'A formal program for theoretical mind uploading', item T5, https://mind-upload.com/projects/theory/#formal-t5 . Background: A. Nerode, Linear Automaton Transformations, Proc. Amer. Math. Soc. 9 (1958), 541–544, https://doi.org/10.1090/S0002-9939-1958-0135681-9 .

import Mathlib.Data.Fintype.Card

namespace MindUploadTheory
theorem upload_needs_distinguishable_states {S S' I O : Type*} [Fintype S']
    (step : S → I → S) (out : S → O) (s₀ : S)
    (step' : S' → I → S') (out' : S' → O) (s₀' : S')
    (hemul : ∀ w : List I, out' (w.foldl step' s₀') = out (w.foldl step s₀))
    (D : Finset (List I))
    (hdist : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      ∃ w : List I, out ((u ++ w).foldl step s₀) ≠ out ((v ++ w).foldl step s₀)) :
    D.card ≤ Fintype.card S' := by sorry
end MindUploadTheory
