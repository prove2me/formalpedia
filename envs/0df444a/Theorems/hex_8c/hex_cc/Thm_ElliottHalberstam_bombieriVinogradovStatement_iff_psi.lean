-- Prove2me | Theorems.hex_8c.hex_cc.Thm_ElliottHalberstam_bombieriVinogradovStatement_iff_psi
-- name    : ElliottHalberstam.bombieriVinogradovStatement_iff_psi
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:52:31.518186+00:00
-- url     : https://prove2.me/theorems/8cccba01-509e-52c1-a7b3-97ba3b06fe20
-- title:
--   The π and ψ forms of the Bombieri–Vinogradov statement are equivalent
-- statement:
--   The statement "for every $\theta < 1/2$ and $A > 0$, $\sum_{q\le x^\theta}\max_{(a,q)=1}|\pi(x;q,a) - \pi(x)/\varphi(q)| \ll_A x/(\log x)^A$" holds if and only if the same statement holds with $\psi(x;q,a) = \sum_{n\le x,\,n\equiv a}\Lambda(n)$ and $\psi(x)$ in place of $\pi(x;q,a)$ and $\pi(x)$.
--
--   _Role:_ transfers the $\psi$ form of Bombieri–Vinogradov, which is what the proof gives, to the classical $\pi$ form.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Equivalence.lean#L474-L490

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.bombieriVinogradovStatement_iff_psi :
    BombieriVinogradovStatement ↔ BombieriVinogradovStatementPsi := by sorry
