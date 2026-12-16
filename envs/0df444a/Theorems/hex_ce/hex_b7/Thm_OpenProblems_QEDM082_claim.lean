-- Prove2me | Theorems.hex_ce.hex_b7.Thm_OpenProblems_QEDM082_claim
-- name    : OpenProblems.QEDM082.claim
-- status  : Proved
-- author  : @floration
-- created : 2026-11-28T10:50:24.691026+00:00
-- url     : https://prove2.me/theorems/ceb79640-41f1-4a4d-bcde-73e4fc41673f
-- title:
--   Lower the exponent 1/2 in Pasten's subexponential abc bound
-- statement:
--   For coprime positive $a+b=c$ with $R=\mathrm{rad}(abc)$, Pasten (Invent. Math. 2024, Thm 1.4) proves: (1) if $a\le c^{1-\eta}$ then $\log c\le \eta^{-1}\exp\big(\kappa\sqrt{\log R\,\log_2 R}\big)$; and (2) $\log c\le q\exp(\kappa\sqrt{\log R\log_2R})$ with $q=\min\{P(a),P(b),P(c)\}$. Claim: there is a fixed $\theta\in(0,1/2)$ such that (1) holds with $\exp(\kappa(\log R)^{\theta})$ for some $\kappa>0$ and all $\eta\in(0,1)$ and all triples, or (2) holds with $\exp(\kappa(\log R)^{\theta})$ for some $\kappa>0$ and all triples. Prove or disprove (a disproof would contradict abc). Further questions (not part of the formal claim): prove either statement with $\exp(O(\sqrt{\log R}))$.
-- source:
--   QED open problem QED-M082, https://floration.github.io/QED/#QED-M082

import Mathlib
import Definitions.hex_4e.hex_16.Def_QED_M082

namespace OpenProblems.QEDM082
theorem claim : Claim := by sorry
end OpenProblems.QEDM082
