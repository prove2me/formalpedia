-- Prove2me | Theorems.hex_61.hex_71.Thm_OAI_FiniteCircle_StandingPrimes_mask_alphabet_ge
-- name    : OAI.FiniteCircle.StandingPrimes.mask_alphabet_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T13:59:16.382375+00:00
-- url     : https://prove2.me/theorems/61711b28-0293-43f1-b97d-f2f25aeda410
-- title:
--   Every mask alphabet has at least two letters
-- statement:
--   A *standing prime array* for $h$ is a function $p\colon\mathbb N\times\mathbb N\to\mathbb N$, $(l,s)\mapsto p_{l,s}$, such that (i) for $1\le l\le h$ and $0\le s<h$ the number $p_{l,s}$ is prime with $h^3<p_{l,s}\le 2h^3$; (ii) these $h^2$ primes are pairwise distinct; (iii) $p_{l,s}=1$ for every other pair $(l,s)$.
--
--   For every $l\ge1$ the *mask tags* of level $l$ are the pairs $T_l=\{(s,b):0\le s<h,\ 0\le b<p_{l,s}\}$, and the *mask alphabets* are $\mathcal A_0=\{0,1\}$ and $\mathcal A_{l}=T_{l}\times\mathcal A_{l-1}$ for $l\ge1$ (defined for all levels, also beyond $h$).
--
--   Let $h\ge1$ and let $p$ be a standing prime array for $h$. Then for every $l\in\mathbb N$,
--
--   $$
--   |\mathcal A_l|\;\ge\;2 .
--   $$
--
--   The binary codes used to encode mask words are constructed for finite alphabets with at least two letters, so this lemma makes those code constructions applicable to the mask alphabet at level $h$.
--
--   **Formalization Note** The alphabet is `MaskAlphabet h p l` and $|\cdot|$ is `Fintype.card`; the statement holds for every natural number `l`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/FiniteCircle/Parameters.lean#L135-L148

import Mathlib
import Definitions.hex_c0.hex_a4.Def_FiniteCircle
import Definitions.hex_ae.hex_e6.Def_OAI_Combinatorics_FiniteCircle_Model
import Definitions.hex_ce.hex_52.Def_OAI_Combinatorics_FiniteCircle_Edit
import Definitions.hex_ba.hex_f7.Def_OAI_Combinatorics_FiniteCircle_Matching
import Definitions.hex_5c.hex_96.Def_OAI_Combinatorics_FiniteCircle_TaggedRows
import Definitions.hex_bf.hex_f6.Def_OAI_Combinatorics_FiniteCircle_PhaseCost
import Definitions.hex_ca.hex_67.Def_OAI_Combinatorics_FiniteCircle_CircleWords
import Definitions.hex_7f.hex_5b.Def_OAI_Combinatorics_FiniteCircle_MaskSeparation
import Definitions.hex_f0.hex_19.Def_OAI_Combinatorics_FiniteCircle_ExcludedSeparation
import Definitions.hex_b2.hex_c8.Def_OAI_Combinatorics_FiniteCircle_MaskDescent
import Definitions.hex_46.hex_6e.Def_OAI_Combinatorics_FiniteCircle_ExcludedDescent
import Definitions.hex_ea.hex_65.Def_OAI_Combinatorics_FiniteCircle_Primes
import Definitions.hex_59.hex_35.Def_OAI_Combinatorics_FiniteCircle_Fourier
import Definitions.hex_ea.hex_c7.Def_OAI_Combinatorics_FiniteCircle_DyadicShifts
import Definitions.hex_71.hex_e6.Def_OAI_Combinatorics_FiniteCircle_MaskBranching
import Definitions.hex_fb.hex_b7.Def_OAI_Combinatorics_FiniteCircle_TreeBranching
import Definitions.hex_75.hex_a7.Def_OAI_Combinatorics_FiniteCircle_Translations
import Definitions.hex_7b.hex_d8.Def_OAI_Combinatorics_FiniteCircle_Distortion

open OAI OAI.FiniteCircle
open scoped BigOperators List
open scoped ComplexConjugate
open RCLike Module

theorem OAI.FiniteCircle.StandingPrimes.mask_alphabet_ge {h : ℕ} {p : ℕ → ℕ → ℕ}
    (hp : StandingPrimes h p) (hh : 1≤h) (l : ℕ) : 2≤Fintype.card (MaskAlphabet h p l) := by sorry
