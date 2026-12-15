-- Prove2me | Theorems.hex_7c.hex_82.Thm_Noncomputability_Advances_Strong_mixed_transfer
-- name    : Noncomputability.Advances.Strong.mixed_transfer
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:16:24.510595+00:00
-- url     : https://prove2.me/theorems/7c82ce08-9bbe-51bf-900a-557c8b13bb62
-- title:
--   Appending a maximally mixed qubit adds one bit of minimum output entropy
-- statement:
--   For a finite-dimensional channel $N$, let $h_n$ be its minimum output entropy per use at positive length $n$, and let $h_\infty=\inf_n h_n$, in bits. There is a channel transformation $N\mapsto N'$ computable on real rational Choi descriptions such that the output dimension doubles and
--
--   $$
--   h_n(N')=h_n(N)+1\quad(n\ge1),
--   \qquad h_\infty(N')=h_\infty(N)+1.
--   $$
--
--   The transformed regularized entropy is strictly positive, which supplies a legal starting point for the exponent reduction.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, proof of Corollary 8, lines 2353–2356.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.Strong.mixed_transfer :
    ∃ (N : Channel → Channel) (g : MatrixCode → MatrixCode), Computable g ∧
      (∀ s T, Encodes s T → Encodes (g s) (N T)) ∧
      ∀ T, (N T).output = 2 * T.output ∧ (∀ n, (N T).h n = T.h n + 1) ∧
        (N T).hInf = T.hInf + 1 := by sorry
