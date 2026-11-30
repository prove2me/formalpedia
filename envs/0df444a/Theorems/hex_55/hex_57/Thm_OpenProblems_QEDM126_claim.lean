-- Prove2me | Theorems.hex_55.hex_57.Thm_OpenProblems_QEDM126_claim
-- name    : OpenProblems.QEDM126.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:57:10.142178+00:00
-- url     : https://prove2.me/theorems/555752b7-c518-5eb1-9363-8832acfd14c3
-- title:
--   Glauber dynamics for colourings mixes rapidly with (1+eps)Delta colours
-- statement:
--   For a finite graph $G$ on $n$ vertices with maximum degree $\Delta$ and an integer $q\ge\Delta+2$, let $\Omega$ be the set of proper $q$-colourings and $P$ the Glauber (Metropolis) chain on $\Omega$: choose $v\in V$ and $c\in[q]$ uniformly at random and set $\sigma(v)=c$ if no neighbour of $v$ has colour $c$. Let $t_{\mathrm{mix}}(G,q)=\min\{t:\max_{\sigma\in\Omega}\|P^t(\sigma,\cdot)-U_\Omega\|_{TV}\le 1/4\}$. Claim: for every $\varepsilon>0$ there are $\Delta_0$ and $C$ such that $t_{\mathrm{mix}}(G,q)\le C n^{C}$ for every graph $G$ with $\Delta(G)\ge\Delta_0$ and every integer $q\ge(1+\varepsilon)\Delta(G)$.
-- source:
--   QED open problem QED-M126, https://floration.github.io/QED/#QED-M126

import Mathlib
import Definitions.hex_80.hex_f0.Def_QED_M126

namespace OpenProblems.QEDM126
theorem claim : Claim := by sorry
end OpenProblems.QEDM126
