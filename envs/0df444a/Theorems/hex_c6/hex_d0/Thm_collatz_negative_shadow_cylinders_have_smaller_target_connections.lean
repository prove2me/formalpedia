-- Prove2me | Theorems.hex_c6.hex_d0.Thm_collatz_negative_shadow_cylinders_have_smaller_target_connections
-- name    : collatz_negative_shadow_cylinders_have_smaller_target_connections
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:12:11.019881+00:00
-- url     : https://prove2.me/theorems/c6d02ded-d9fd-5aaa-8e8d-d194bfdc36b4
-- title:
--   Forty smaller Collatz connections from paired negative shadow orbits
-- statement:
--   On 40 mixed congruence progressions across the 29 sufficient classes, each input has a strictly smaller positive input in the same sufficient set with a common ordinary Collatz orbit point.
-- source:
--   Negative-shadow connections for the 29-class convergence residual.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate

theorem collatz_negative_shadow_cylinders_have_smaller_target_connections (n : ℕ)
    (h : ∃ modulus residue : ℕ, (modulus,residue) ∈ ([
      (26873856, 26867477), (859963392, 859930850), (20639121408, 20639082548),
      (1289945088, 1289762048), (82556485632, 82556433812), (27518828544, 27510332960),
      (1981355655168, 1981346949632), (6879707136, 6879629396), (429981696, 429969728),
      (3439853568, 3439723988), (859963392, 859939328), (107495424, 107491232),
      (3439853568, 3439842896), (13759414272, 13757494592), (2641807540224, 2641805882984),
      (27518828544, 27518713301), (3439853568, 3439817300), (495338913792, 495338667572),
      (13759414272, 13759200938), (15850845241344, 15850844332544), (859963392, 859369925),
      (330225942528, 330225316256), (859963392, 859881926), (20639121408, 20639000576),
      (859963392, 859960901), (61917364224, 61916974634), (1719926784, 1716722768),
      (123834728448, 123834726200), (13759414272, 13758631508), (990677827584, 990676349354),
      (26873856, 26872337), (26873856, 26872580), (3359232, 3358037),
      (13436928, 13416212), (26873856, 26853221), (2579890176, 2579889629),
      (107495424, 107494958), (123834728448, 123834708299), (14348907, 14348846),
      (59049, 59042)
    ] : List (ℕ×ℕ)) ∧ n % modulus = residue) :
    ∃ k t u : ℕ, 0<k ∧ k<n ∧ k%6561∈([182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554] : List ℕ) ∧
      collatzStep^[t] n=collatzStep^[u] k := by sorry
