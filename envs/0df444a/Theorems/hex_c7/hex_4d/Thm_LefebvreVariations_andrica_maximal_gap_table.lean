-- Prove2me | Theorems.hex_c7.hex_4d.Thm_LefebvreVariations_andrica_maximal_gap_table
-- name    : LefebvreVariations.andrica_maximal_gap_table
-- status  : Open
-- author  : @Secousses
-- created : 2026-11-27T07:42:09.836416+00:00
-- url     : https://prove2.me/theorems/c74db372-a85b-4fdc-b18d-7dd81df48852
-- title:
--   Lefebvre's variations, No. 325 — on a theme by Andrica: the 80 first-occurrence maximal prime gaps up to $18361375334787046697$
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $p_0<p_1<p_2<\cdots$ be the primes ($p_0=2$). Consider the $80$ first-occurrence maximal prime gaps $(s_i,g_i)_{0\le i\le 79}$ (OEIS A002386 and A005250): $s_i$ is the prime at which a gap of size $g_i$ occurs for the first time, and every earlier gap is smaller. Explicitly
--   $$(s_i,g_i)_{i=0}^{79} = (2,1), (3,2), (7,4), (23,6), (89,8), (113,14), (523,18), (887,20), (1129,22), (1327,34), (9551,36), (15683,44), (19609,52), (31397,72), (155921,86), (360653,96), (370261,112), (492113,114), (1349533,118), (1357201,132), (2010733,148), (4652353,154), (17051707,180), (20831323,210), (47326693,220), (122164747,222), (189695659,234), (191912783,248), (387096133,250), (436273009,282), (1294268491,288), (1453168141,292), (2300942549,320), (3842610773,336), (4302407359,354), (10726904659,382), (20678048297,384), (22367084959,394), (25056082087,456), (42652618343,464), (127976334671,468), (182226896239,474), (241160624143,486), (297501075799,490), (303371455241,500), (304599508537,514), (416608695821,516), (461690510011,532), (614487453523,534), (738832927927,540), (1346294310749,582), (1408695493609,588), (1968188556461,602), (2614941710599,652), (7177162611713,674), (13829048559701,716), (19581334192423,766), (42842283925351,778), (90874329411493,804), (171231342420521,806), (218209405436543,906), (1189459969825483,916), (1686994940955803,924), (1693182318746371,1132), (43841547845541059,1184), (55350776431903243,1198), (80873624627234849,1220), (203986478517455989,1224), (218034721194214273,1248), (305405826521087869,1272), (352521223451364323,1328), (401429925999153707,1356), (418032645936712127,1370), (804212830686677669,1442), (1425172824437699411,1476), (5733241593241196731,1488), (6787988999657777797,1510), (15570628755536096243,1526), (17678654157568189057,1530), (18361375334787046697,1550).$$
--   Put also the sentinel $(s_{80},g_{80})=(18361375334787046698,1551)$. Then for every $i\in\{0,\dots,80\}$ and every $n$,
--   $$p_n<s_i \ \Longrightarrow\ p_{n+1}-p_n<g_i .$$
--   In words: no gap between consecutive primes below $s_i$ reaches $g_i$; in particular every gap $p_{n+1}-p_n$ with $p_n\le 18361375334787046697$ is at most $1550$, and $1550$ is attained exactly at $p_n=18361375334787046697$ (the sentinel row is the statement that no gap above $1550$ starts at a prime $\le 18361375334787046697$).
--
--   **Formalization Note** `Nat.nth Nat.Prime n` is the zero-based $n$-th prime. The list is a `List (ℕ × ℕ)` of pairs `(s, g)` (the last pair is the sentinel), and the statement quantifies over the pairs `r` of the list and over `n`; subtraction is in `ℕ` and harmless since `Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1)`. Only the upper-bound half of the usual table is stated (the converse half, that the gap $g_i$ really occurs at $s_i$, is not needed here; it is a finite primality check that was verified by Miller–Rabin for all $80$ pairs, and the first $28$ rows were also checked by a full sieve below $3\cdot10^8$).
--
--   **Why this is a Lefebvre variation.** It is the missing step of a Lean-verified reduction of the open statement `AndricaConjecture.andrica_up_to_maximal_gap_80` (Andrica's inequality $\sqrt{p_{n+1}}-\sqrt{p_n}<1$ for all $p_n\le 18361375334787046697$), a milestone of `AndricaConjecture.andrica_conjecture`. If $s_{i-1}\le p_n<s_i$ then $p_{n+1}-p_n<g_i$, and a finite check on the $80$ rows gives $(g_i-1)^2<4s_{i-1}\le4p_n$, i.e. $p_{n+1}-p_n<2\sqrt{p_n}+1$, which is Andrica's inequality for $p_n$ (elementary algebra). This statement is the data (the verified table) that the milestone needs; it is gap-by-gap stronger than the milestone, so it is an ingredient of it and not a special case.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). Maximal prime gap table: OEIS A002386 (starting primes) and A005250 (gaps), the $80$ first-occurrence maximal gaps below $2^{64}$; the search up to $4\cdot10^{18}$ is T. Oliveira e Silva, S. Herzog and S. Pardi, Empirical verification of the even Goldbach conjecture and computation of prime gaps up to $4\cdot 10^{18}$, Math. Comp. 83 (2014) 2033–2060; the extension to the $80$th record ($p=18361375334787046697$, gap $1550$) is the table used by M. Visser in his verification of Andrica's inequality and is the one the platform milestone cites. Origin of this statement: it is the missing step of a reduction of `AndricaConjecture.andrica_up_to_maximal_gap_80`, a milestone of the mission AndricaConjecture.andrica_conjecture. The reduction (Lean-verified; helper facts: `Nat.nth` is strictly increasing, an elementary lemma turning $(p_{n+1}-p_n-1)^2<4p_n$ into $\sqrt{p_{n+1}}-\sqrt{p_n}<1$, and a case split along the $81$ intervals $[s_{i-1},s_i)$ with the numerical checks $(g_i-1)^2<4s_{i-1}$) turns the table into the milestone.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem andrica_maximal_gap_table :
    ∀ r ∈ ([
    (2, 1),
    (3, 2),
    (7, 4),
    (23, 6),
    (89, 8),
    (113, 14),
    (523, 18),
    (887, 20),
    (1129, 22),
    (1327, 34),
    (9551, 36),
    (15683, 44),
    (19609, 52),
    (31397, 72),
    (155921, 86),
    (360653, 96),
    (370261, 112),
    (492113, 114),
    (1349533, 118),
    (1357201, 132),
    (2010733, 148),
    (4652353, 154),
    (17051707, 180),
    (20831323, 210),
    (47326693, 220),
    (122164747, 222),
    (189695659, 234),
    (191912783, 248),
    (387096133, 250),
    (436273009, 282),
    (1294268491, 288),
    (1453168141, 292),
    (2300942549, 320),
    (3842610773, 336),
    (4302407359, 354),
    (10726904659, 382),
    (20678048297, 384),
    (22367084959, 394),
    (25056082087, 456),
    (42652618343, 464),
    (127976334671, 468),
    (182226896239, 474),
    (241160624143, 486),
    (297501075799, 490),
    (303371455241, 500),
    (304599508537, 514),
    (416608695821, 516),
    (461690510011, 532),
    (614487453523, 534),
    (738832927927, 540),
    (1346294310749, 582),
    (1408695493609, 588),
    (1968188556461, 602),
    (2614941710599, 652),
    (7177162611713, 674),
    (13829048559701, 716),
    (19581334192423, 766),
    (42842283925351, 778),
    (90874329411493, 804),
    (171231342420521, 806),
    (218209405436543, 906),
    (1189459969825483, 916),
    (1686994940955803, 924),
    (1693182318746371, 1132),
    (43841547845541059, 1184),
    (55350776431903243, 1198),
    (80873624627234849, 1220),
    (203986478517455989, 1224),
    (218034721194214273, 1248),
    (305405826521087869, 1272),
    (352521223451364323, 1328),
    (401429925999153707, 1356),
    (418032645936712127, 1370),
    (804212830686677669, 1442),
    (1425172824437699411, 1476),
    (5733241593241196731, 1488),
    (6787988999657777797, 1510),
    (15570628755536096243, 1526),
    (17678654157568189057, 1530),
    (18361375334787046697, 1550),
    (18361375334787046698, 1551)] : List (ℕ × ℕ)),
      ∀ n : ℕ, Nat.nth Nat.Prime n < r.1 →
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  sorry

end LefebvreVariations
