-- Prove2me | Theorems.hex_6b.hex_69.Thm_PairwiseQHT_proposition_2
-- name    : PairwiseQHT.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:57.150489+00:00
-- url     : https://prove2.me/theorems/6b697dcd-d1ab-559a-9478-8035e25d4140
-- title:
--   Proposition 2 — Hellinger–χ² inequality ‖X^{1/2} − Y^{1/2}‖₂² ≤ ⟨X − Y, Ω_Y^{-1}(X − Y)⟩ (corrected: ker Y ⊆ ker X, Ω_Y^{-1} on the range)
-- statement:
--   Let $X,Y\ge0$ be operators on a finite-dimensional complex Hilbert space with $\ker Y\subseteq\ker X$, and $\Omega_Y=(L_Y+R_Y)/2$ with $L_Y(X)=YX$, $R_Y(X)=XY$. Then
--   $$\|X^{1/2}-Y^{1/2}\|_2^2\ \le\ \langle X-Y,\ \Omega_Y^{-1}(X-Y)\rangle,$$
--   where $\langle X,Y\rangle=\operatorname{Tr}X^\dagger Y$, $\|X\|_2^2=\langle X,X\rangle$, and $\Omega_Y^{-1}$ is the inverse of $\Omega_Y$ on its range (the Moore–Penrose inverse; the ordinary inverse when $Y>0$).
--
--   Differences from the source:
--   - correction: X, Y ≥ 0 with Ω_Y^{-1} (undefined for singular Y; the proof takes y_j > 0) → X, Y ≥ 0 with ker Y ⊆ ker X and Ω_Y^{-1} the Moore–Penrose inverse pinv (omega Y); reason: with the Moore–Penrose inverse and no support condition the claim is false (Y = 0, X ≠ 0: Tr X ≤ 0); ker Y ⊆ ker X contains the proof's case Y > 0, reduces to it on supp Y, and is the case Theorem 1 uses in (20) (supp G ⊆ supp D); excluded: supp X ⊄ supp Y, where the printed right side is undefined
--   - reading: X, Y ≥ 0 (no dimension stated) → a finite-dimensional complex Hilbert space; reason: Ω_Y^{-1} and the proof (finite eigenbases, sums (11)-(13)) are finite-dimensional; p. 5 only suggests infinite-dimensional validity
--   - encoding: ‖X‖₂² = ⟨X, X⟩, ⟨X, Y⟩ = Tr X†Y → real part of the published hilbertSchmidtInner; reason: the values are real
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Proposition 2, p. 3

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_ac.hex_c0.Def_PairwiseQHT_Superop

open QAlgorithms.Papers.Independent.Next46.P02
open scoped ComplexOrder

namespace PairwiseQHT

/-- Lee–Lami, arXiv:2609.28440v1, Proposition 2 (Hellinger–χ² inequality), p. 3: for positive
`X, Y` on a finite-dimensional complex Hilbert space with `ker Y ⊆ ker X`,
`‖X^{1/2} − Y^{1/2}‖₂² ≤ ⟨X − Y, Ω_Y^{-1}(X − Y)⟩`, `Ω_Y = (L_Y + R_Y)/2`, the inverse taken on
the range (Moore–Penrose), `⟨X, Y⟩ = Tr X†Y`. -/
theorem proposition_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (X Y : H →L[ℂ] H) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hker : ∀ v : H, Y v = 0 → X v = 0) :
    (hilbertSchmidtInner (CFC.sqrt X - CFC.sqrt Y) (CFC.sqrt X - CFC.sqrt Y)).re ≤
      (hilbertSchmidtInner (X - Y) (pinv (omega Y) (X - Y))).re := by sorry
