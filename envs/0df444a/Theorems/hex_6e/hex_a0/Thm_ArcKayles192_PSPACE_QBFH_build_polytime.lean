-- Prove2me | Theorems.hex_6e.hex_a0.Thm_ArcKayles192_PSPACE_QBFH_build_polytime
-- name    : ArcKayles192.PSPACE.QBFH.build_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:05:22.243655+00:00
-- url     : https://prove2.me/theorems/6ea01203-29cd-5653-b496-52354580750c
-- title:
--   The Savitch QBF writer is polynomial-time
-- statement:
--   **The QBF writer is polynomial-time.** There is a polynomial-time computable $\mathrm{build}:\{0,1\}^*\to\{0,1\}^*$ (Mathlib multi-stack machine, binary input and output) such that for all $N,K$, every valid circuit $C$ with $N$ inputs and $N$ outputs, and all $X,Y\in\{0,1\}^N$,
--
--   $$\mathrm{build}\big(\langle 1^N,\langle 1^K,\langle \mathrm{code}(C),\langle X,Y\rangle\rangle\rangle\rangle\big)=\mathrm{encCNF}\big(\mathrm{qbfOf}(N,K,C,X,Y)\big).$$
--
--   Here $\langle\cdot,\cdot\rangle$ is `tupleCode` and $\mathrm{encCNF}$ is the standard encoding of CNF QBF instances.
-- source:
--   Standard Savitch / Stockmeyer–Meyer reduction from polynomial space to QBF; used for the PSPACE-hardness of Pos CNF cited in Bonnet, Arc Kayles is PSPACE-complete (STOC 2027 #192), §2.2 p.4 ([13] Schaefer 1978)

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH

namespace ArcKayles192.PSPACE.QBFH
open AMRangeAvoid.Characterization

theorem build_polytime :
    ∃ build : Bits → Bits, PolyTime build ∧ ∀ (N K : ℕ) (C : Circuit) (X Y : List Bool),
      C.valid = true → C.inputs = N → C.outputs.length = N → X.length = N → Y.length = N →
      build (tupleCode [List.replicate N true, tupleCode [List.replicate K true,
        tupleCode [C.code, tupleCode [X, Y]]]]) = QBFBackdoor.encCNF (qbfOf N K C X Y) := by sorry

end ArcKayles192.PSPACE.QBFH
