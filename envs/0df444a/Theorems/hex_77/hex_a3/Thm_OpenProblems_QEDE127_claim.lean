-- Prove2me | Theorems.hex_77.hex_a3.Thm_OpenProblems_QEDE127_claim
-- name    : OpenProblems.QEDE127.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:50:17.219616+00:00
-- url     : https://prove2.me/theorems/77a3d151-f2d2-4994-86c1-f6e38b5b4f5a
-- title:
--   Two colours, sums of at most two: does every solution compute the halting problem?
-- statement:
--   For $H\subseteq\mathbb N_{>0}$ let $FS^{\le2}(H)=H\cup\{x+y:x,y\in H,\ x\ne y\}$. Decide whether there exists a computable $c:\mathbb N_{>0}\to\{0,1\}$ such that every infinite $H\subseteq\mathbb N_{>0}$ on which $FS^{\le2}(H)$ is $c$-monochromatic satisfies $\emptyset'\le_T H$. Either answer is a solution. (A relativizable positive answer gives $\mathsf{RCA}_0\vdash\mathsf{HT}^{\le2}_2\to\mathsf{ACA}_0$.)
-- source:
--   QED open problem QED-E127, https://floration.github.io/QED/#QED-E127

import Mathlib
import Definitions.hex_b8.hex_35.Def_QED_E127

namespace OpenProblems.QEDE127
theorem claim : Claim := by sorry
end OpenProblems.QEDE127
