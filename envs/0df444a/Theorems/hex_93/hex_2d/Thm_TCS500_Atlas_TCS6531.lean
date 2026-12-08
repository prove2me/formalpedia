-- Prove2me | Theorems.hex_93.hex_2d.Thm_TCS500_Atlas_TCS6531
-- name    : TCS500.Atlas.TCS6531
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:28.20785+00:00
-- url     : https://prove2.me/theorems/932d9ddd-f57d-5f26-8f19-e5d43afe3587
-- title:
--   L versus P (TCS-6531)
-- statement:
--   Is $\mathrm{L}=\mathrm{P}$? Equivalently, can a deterministic algorithm decide Circuit Value using $O(\log(N+2))$ work space on every input of $N$ bits?
--
--   Use the uniform [logspace](https://vaclavrozhon.github.io/atlas/definitions.html#space) and [polynomial-time](https://vaclavrozhon.github.io/atlas/definitions.html#p-np) conventions. Circuit Value supplies a [Boolean circuit](https://vaclavrozhon.github.io/atlas/definitions.html#boolean-circuits) in topological order, Boolean values for its inputs and one designated output. Its AND, OR and NOT gates may have unrestricted circuit depth. The instance gives the whole DAG and input assignment, totaling $N$ bits. Accept when the output is one, and reject malformed inputs. The machine can revisit its read-only input, has only ordinary initially blank work tapes, and must halt on every input.
--
--   Prove $\mathrm{L}=\mathrm{P}$ or $\mathrm{L}\ne \mathrm{P}$ in the read-only-input model defined here. Equality means that every polynomial-time decision language admits a halting deterministic logarithmic-space machine; inequality means that at least one such language admits none.
-- source:
--   TCS-6531, L versus P, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6531. Avi Wigderson Mathematics and Computation, Chapter 14, especially Section 14.1, basic space complexity and open separations https://www.math.ias.edu/files/Book-online-Aug0619.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Computation.lean (AtlasA.TCS6531).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS6531 :
    AtlasA.TCS6531 := by sorry
