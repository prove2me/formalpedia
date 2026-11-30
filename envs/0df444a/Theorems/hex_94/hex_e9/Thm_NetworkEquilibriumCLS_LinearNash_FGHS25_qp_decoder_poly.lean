-- Prove2me | Theorems.hex_94.hex_e9.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_qp_decoder_poly
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.qp_decoder_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:12:38.591495+00:00
-- url     : https://prove2.me/theorems/94e9bd7f-52ef-401a-94d6-253ec214760d
-- title:
--   Answer map of the FGHS25 reduction
-- statement:
--   The answer map of Proposition 3.1 is polynomial-time computable: there is a polynomial-time computable $g$ such that for every instance encoding $s$ of 2D-linear-KKT and every rational vector $v=(y,z)$ of the matching dimension, $g$ applied to the tagged pair $(s,v)$ returns the encoding of $(y_1,y_2)$.
--
--   This is the decoding step of the reduction: a solution of the 2D-linear-KKT instance is read off from the first two coordinates of a KKT point of the QP.
--
--   **Formalization Note** The pair is the platform's `pairCode`; vectors are encoded with `encVector`; $y_1,y_2$ are the coordinates `inIdx gates 0`, `inIdx gates 1`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, proof of Proposition 3.1 (p. 16: '(y1, y2) must be a solution to the original 2D-linear-KKT instance')

import Mathlib
import Definitions.hex_a3.hex_57.Def_NetworkEquilibriumCLS_LinearNash_FGHS25QP

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem qp_decoder_poly : ∃ g : List (Option (Bool ⊕ Bool)) → List Bool, PolyTime g ∧
    ∀ (gates : List TLGate) (ε δ' : ℚ) (z : Fin (mV gates) → ℚ),
      g (pairCode (encTL gates ε δ') (encVector z)) = encVector (fun i : Fin 2 => z (inIdx gates i)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
