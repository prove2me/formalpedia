-- Prove2me | Theorems.hex_5e.hex_89.Thm_EnumeratingComplexity224_Dichotomy_slow_measurable
-- name    : EnumeratingComplexity224.Dichotomy.slow_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:56:47.195859+00:00
-- url     : https://prove2.me/theorems/5e89dfb3-862a-5a1b-960d-06c043e805ae
-- title:
--   Exact-output events are measurable
-- statement:
--   For every set $S\subseteq\mathbb N$:
--
--   1. the event $\{w : N_{k,l}(w)=S\}$ is measurable for the slow process $N_{k,l}$;
--   2. the event $\{w : P(w,y)=S\}$ is measurable for every machine $P$ and auxiliary input $y$.
--
--   As in footnote 1, each event "$n$ is eventually enumerated" is a countable union of cylinders, and exact output is a countable intersection of such events and of their complements.
-- source:
--   Shekhovtsov, Vereshchagin, Zakharov, Enumerating Complexity Revisited, STOC 2027 submission #224, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/224.pdf, footnote 1, p.5

import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

namespace EnumeratingComplexity224.Dichotomy

theorem slow_measurable (m p : Machine) :
    (∀ (k l : ℕ) (S : Set ℕ), MeasurableSet {w | slowOutput m p k l w = S}) ∧
    (∀ (y : Word) (S : Set ℕ), MeasurableSet {w | enumerated p [] y w = S}) := by sorry

end EnumeratingComplexity224.Dichotomy
