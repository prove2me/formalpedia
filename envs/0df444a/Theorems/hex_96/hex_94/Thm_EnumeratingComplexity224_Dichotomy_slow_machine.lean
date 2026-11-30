-- Prove2me | Theorems.hex_96.hex_94.Thm_EnumeratingComplexity224_Dichotomy_slow_machine
-- name    : EnumeratingComplexity224.Dichotomy.slow_machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:56:56.184882+00:00
-- url     : https://prove2.me/theorems/96949ab4-b656-58b6-8deb-706bbbc5f59d
-- title:
--   The slow process is realized by one conditional machine
-- statement:
--   For fixed machine codes $M^*$ and $P^*$ there is a single machine $Q$ of the effective interpreter model with the following property. On auxiliary input $\langle k\rangle l$ (the pair encoding `pairInput`) and every random tape $w$, $Q$ enumerates exactly the output $N(w)=\bigcup_t N^t(w)$ of the slow process with parameters $k,l$:
--
--   $$Q(w,\langle k\rangle l)=N_{k,l}(w).$$
--
--   This makes $N$ a legitimate conditional enumerator, so the optimality of $R(\cdot\mid\cdot)$ applies to it in the proof of Theorem 1.
-- source:
--   Shekhovtsov, Vereshchagin, Zakharov, Enumerating Complexity Revisited, STOC 2027 submission #224, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/224.pdf, §3.1 pp.7–8 (the machine N receiving ⟨k⟩l) and Lemma 14(b)

import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

namespace EnumeratingComplexity224.Dichotomy

theorem slow_machine (m p : Machine) :
    ∃ q : Machine, ∀ (k l : ℕ) (w : Tape),
      enumerated q [] (pairInput k l) w = slowOutput m p k l w := by sorry

end EnumeratingComplexity224.Dichotomy
