-- Prove2me | Theorems.hex_4c.hex_6f.Thm_OpenProblems_QEDE068_claim
-- name    : OpenProblems.QEDE068.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:54:16.304209+00:00
-- url     : https://prove2.me/theorems/4c6fd5f7-bcf5-4f6c-8df7-1f3fe52e6964
-- title:
--   Singularities of the permanental hypersurface
-- statement:
--   Let $X_n=\{\operatorname{per}_n=0\}\subset\mathbb A^{n^2}_{\mathbb C}$ and let $\tilde\alpha(X_n)$ be Saito's minimal exponent (the smallest root of $b_{\operatorname{per}_n}(-s)/(1-s)$), so that $\operatorname{lct}(\mathbb A^{n^2},X_n)=\min\{1,\tilde\alpha(X_n)\}$ and $X_n$ has rational singularities iff $\tilde\alpha(X_n)>1$, i.e. iff $b_{\operatorname{per}_n}(s)=(s+1)q(s)$ with every root of $q$ less than $-1$. For $n=2$, $X_2$ is a nondegenerate quadric cone in $\mathbb A^4$ and $\tilde\alpha=2$. For $\det_n$ the Bernstein--Sato polynomial is $\prod_{i=1}^n(s+i)$, so $\tilde\alpha(\{\det_n=0\})=2$ for all $n$. Claim: for every $n\ge1$, $X_n$ has rational singularities; formally, some $b(s)=(s+1)q(s)$ with $q\ne0$ and all roots of $q$ of real part $<-1$ satisfies $P(s)\operatorname{per}_n^{s+1}=b(s)\operatorname{per}_n^s$ for some $P(s)\in D_{n^2}[s]$. Prove or disprove (a disproof is an $n$ with $\tilde\alpha(X_n)\le1$). Note: restricting to a generic linear subspace of dimension $r=\operatorname{codim}\operatorname{Sing}(X_n)$ gives an isolated homogeneous singularity, so $\tilde\alpha(X_n)\ge r/n$. Since $6\le r\le 2n$ is known and $r=2n$ is conjectured, that conjecture would give $\tilde\alpha(X_n)\ge2$ and rational singularities. Further questions (not part of the formal claim): determine $\tilde\alpha(X_n)$ for all $n\ge3$ (in particular for $n=3$); is $\tilde\alpha(X_n)=2$ for all $n$, or does $\tilde\alpha(X_n)\to\infty$?
-- source:
--   QED open problem QED-E068, https://floration.github.io/QED/#QED-E068

import Mathlib
import Definitions.hex_d3.hex_d2.Def_QED_E068

namespace OpenProblems.QEDE068
theorem claim : Claim := by sorry
end OpenProblems.QEDE068
