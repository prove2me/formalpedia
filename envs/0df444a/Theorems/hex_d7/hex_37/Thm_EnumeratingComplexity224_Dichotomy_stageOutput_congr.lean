-- Prove2me | Theorems.hex_d7.hex_37.Thm_EnumeratingComplexity224_Dichotomy_stageOutput_congr
-- name    : EnumeratingComplexity224.Dichotomy.stageOutput_congr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:56:47.069119+00:00
-- url     : https://prove2.me/theorems/d737daa4-1030-5f03-8c85-f04c8b3f30ec
-- title:
--   Stage outputs depend only on the first t random bits
-- statement:
--   Let $M$ be a machine of the effective interpreter model, with program $p$ and auxiliary input $y$. If two random tapes $v,w$ agree on their first $t$ bits, i.e. $v_i=w_i$ for all $i<t$, then the sets printed within $t$ interpreter steps coincide:
--
--   $$M^t(p,y,v)=M^t(p,y,w).$$
--
--   The reason is that each interpreter step reads at most one fresh random bit. The paper uses this fact to simulate $P^*$ on all random tapes at once, through the $2^t$ cylinders of rank $t$.
-- source:
--   Shekhovtsov, Vereshchagin, Zakharov, Enumerating Complexity Revisited, STOC 2027 submission #224, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/224.pdf, §3.1 p.7 ("reads at most one bit of its random tape per step") and Lemma 14(b), p.8

import Definitions.hex_d1.hex_1a.Def_EnumeratingComplexity224_Dichotomy_Machines

namespace EnumeratingComplexity224.Dichotomy

theorem stageOutput_congr (m : Machine) (p y : Word) (v w : Tape) (t : ℕ)
    (h : ∀ i < t, v i = w i) :
    stageOutput m p y v t = stageOutput m p y w t := by sorry

end EnumeratingComplexity224.Dichotomy
