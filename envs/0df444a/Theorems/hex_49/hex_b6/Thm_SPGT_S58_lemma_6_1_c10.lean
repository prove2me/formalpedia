-- Prove2me | Theorems.hex_49.hex_b6.Thm_SPGT_S58_lemma_6_1_c10
-- name    : SPGT.S58.lemma_6_1_c10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:31:08.513241+00:00
-- url     : https://prove2.me/theorems/49b6290a-4504-5ae6-b011-1d941885926f
-- title:
--   CRST 6.1, claim (10): three tracks at a vertex
-- statement:
--   Let $A$ be the vertex set of a line graph $L(H)\subseteq G$ and let $W\subseteq V(G)$ be a set of edges of $H$ satisfying claim (9): for every even track of $H$ of length at least $4$ whose end-edges are in $W$ and whose internal edges are not, every edge in $W$ meets both of the first two or both of the last two edges of the track.
--
--   Let $P_1,P_2,P_3$ be tracks of $H$ with a common end $v$ and otherwise vertex-disjoint, each containing an edge in $W$; write $a_i$ for the edge of $P_i$ incident with $v$. Then
--   $$\#\{i\in\{1,2,3\} : a_i\in W\}\ \ge\ 2 .$$
--
--   This is claim (10) in the proof of CRST 6.1, used repeatedly in claims (12) and (13).
--
--   **Formalization Note** Each track $P_i$ is given as an induced path $a_i P_i$ of $G$ inside $A$ (its edges in order from $v$); "otherwise disjoint with common end $v$" is expressed by TrackPair: the paths are disjoint and the only adjacencies between two of them join their first vertices.
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), proof of Theorem 6.1 (even case), claim (10), p. 90

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_2f.hex_1d.Def_SPGT_S61f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

open StrongPerfectGraph.Main SPGT

namespace SPGT.S58

theorem lemma_6_1_c10 {V : Type*} (G : SimpleGraph V) (A Xs : Set V)
    (h9 : SPGT.S61f.PenultProp G A Xs) (a₁ a₂ a₃ : V) (P₁ P₂ P₃ : List V)
    (hP₁ : IsInducedPath G (a₁ :: P₁)) (hP₂ : IsInducedPath G (a₂ :: P₂))
    (hP₃ : IsInducedPath G (a₃ :: P₃))
    (hA₁ : ∀ x ∈ a₁ :: P₁, x ∈ A) (hA₂ : ∀ x ∈ a₂ :: P₂, x ∈ A) (hA₃ : ∀ x ∈ a₃ :: P₃, x ∈ A)
    (hX₁ : ∃ x ∈ a₁ :: P₁, x ∈ Xs) (hX₂ : ∃ x ∈ a₂ :: P₂, x ∈ Xs) (hX₃ : ∃ x ∈ a₃ :: P₃, x ∈ Xs)
    (h₁₂ : SPGT.S61f.TrackPair G (a₁ :: P₁) (a₂ :: P₂))
    (h₁₃ : SPGT.S61f.TrackPair G (a₁ :: P₁) (a₃ :: P₃))
    (h₂₃ : SPGT.S61f.TrackPair G (a₂ :: P₂) (a₃ :: P₃)) :
    (a₁ ∈ Xs ∧ a₂ ∈ Xs) ∨ (a₁ ∈ Xs ∧ a₃ ∈ Xs) ∨ (a₂ ∈ Xs ∧ a₃ ∈ Xs) := by sorry

end SPGT.S58
