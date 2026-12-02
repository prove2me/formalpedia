-- Prove2me | Theorems.hex_54.hex_bd.Thm_StudentTeacher976_Adaptivity_simultaneous_winning_under_reply_encoding
-- name    : StudentTeacher976.Adaptivity.simultaneous_winning_under_reply_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T07:55:21.888219+00:00
-- url     : https://prove2.me/theorems/54bd4fa4-4d93-5ee0-86f8-4cde0cc0cfe9
-- title:
--   Winning simultaneous games under causal reply encoding
-- statement:
--   Consider two simultaneous-query games with $n$ rounds and $q$ candidates per round. Let $e$ encode individual target replies as source replies, and let $d$ decode source candidates as target candidates. The two games may have different reply and candidate types. Write $E(H)$ for the history obtained by applying $e$ to every reply in every batch.
--
--   Assume every legal target history has exactly $n$ batches of $q$ allowed replies, $E$ sends legal target histories to legal source histories, and the source student $g$ produces exactly $q$ candidates on every encoded legal target prefix. Suppose a passing source check against an encoded allowed reply implies a passing target check after decoding its candidate. Finally, assume $g$ wins against every legal complete source history.
--
--   Then the causal target student
--
--   $$f(t,H)=d\bigl[g(t,E(H))\bigr]$$
--
--   wins against every legal complete target history, at the same round and query budgets:
--
--   $$\forall H\text{ legal},\quad\exists t<n\ \exists j<q:\ P\bigl(f(t,H_{<t})_j,H_{t,j}\bigr).$$
--
--   Here $d[\cdot]$ denotes pointwise mapping of the candidate batch. Reply encoding commutes with taking preceding batches, so the current reply batch is never an input to the target student. No compatibility is required between the default values used for out-of-range list access, since the shape and candidate-count hypotheses ensure the selected indices are in range.
--
--   This is the semantic transport step used when the raw coordinate/witness refutations of §3.1 are serialized from structured tuple replies. Computational realizers, output bounds and predicate-translation contracts must be established separately; relation equality alone supplies none of them.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp19–20: conversion between raw input of length m=nk and the structured student taking a tuple, round and preceding counterexamples; Definition1.2 p7: simultaneous batches and universal complete reply histories. Derived semantic reply-serialization lemma with explicit legality, exact candidate-count and pointwise test contracts.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.simultaneous_winning_under_reply_encoding {α β γ δ : Type} (n q : ℕ)
    (targetLegal : List (List α) → Prop) (sourceLegal : List (List γ) → Prop)
    (allowed : α → Prop)
    (encode : α → γ) (decode : δ → β)
    (targetTest : β → α → Prop) (sourceTest : δ → γ → Prop)
    (g : ℕ → List (List γ) → List δ)
    (a₀ : α) (b₀ : β) (c₀ : γ) (d₀ : δ)
    (hshape : ∀ H,targetLegal H → H.length=n ∧ ∀ B∈H,B.length=q ∧ ∀ a∈B,allowed a)
    (hlegal : ∀ H,targetLegal H → sourceLegal (H.map (List.map encode)))
    (hcount : ∀ H,targetLegal H → ∀ t,t<n →
      (g t ((H.take t).map (List.map encode))).length=q)
    (htransport : ∀ a,allowed a → ∀ y,sourceTest y (encode a) → targetTest (decode y) a)
    (hwin : ∀ K,sourceLegal K → ∃ t,t<n ∧ ∃ j,j<q ∧
      sourceTest ((g t (K.take t)).getD j d₀) ((K.getD t []).getD j c₀)) :
    ∀ H,targetLegal H → ∃ t,t<n ∧ ∃ j,j<q ∧
      targetTest (((g t ((H.take t).map (List.map encode))).map decode).getD j b₀)
        ((H.getD t []).getD j a₀) := by sorry
