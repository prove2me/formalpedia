-- Prove2me | Theorems.hex_ce.hex_8f.Thm_EnumeratingComplexity224_Dichotomy_stage_primrec
-- name    : EnumeratingComplexity224.Dichotomy.stage_primrec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:05.879278+00:00
-- url     : https://prove2.me/theorems/ce8fdfc5-bda9-5247-8d14-f1c628370eab
-- title:
--   Stage outputs are primitive recursive in program, tape prefix and time
-- statement:
--   Fix a machine code $M$. The following map is primitive recursive:
--
--   $$(p,u,t)\ \longmapsto\ \text{the sorted list of } M^t(p,\emptyset,u0^\infty).$$
--
--   It sends a program $p$, a finite random prefix $u$ (extended by zeros) and a step count $t$ to the set printed within $t$ interpreter steps.
--
--   This is the effective simulation of $P^*$ on all rank-$t$ cylinders and of $M^*$ on all short programs. The process $N$ performs these simulations at every stage.
-- source:
--   Shekhovtsov, Vereshchagin, Zakharov, Enumerating Complexity Revisited, STOC 2027 submission #224, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/224.pdf, Lemma 14(b), p.8 (the process is computable) and Remark 15

import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

namespace EnumeratingComplexity224.Dichotomy

theorem stage_primrec (m : Machine) :
    Primrec (fun x : Word × Word × ℕ =>
      (stageOutput m x.1 [] (extend x.2.1) x.2.2).sort (· ≤ ·)) := by sorry

end EnumeratingComplexity224.Dichotomy
