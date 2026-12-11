-- Prove2me | Theorems.hex_70.hex_98.Thm_BornRigidity_d2_trine_and_sic_2design_zeros
-- name    : BornRigidity.d2_trine_and_sic_2design_zeros
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:32:41.505999+00:00
-- url     : https://prove2.me/theorems/7098907b-5f0b-5724-97f5-9606f6412204
-- title:
--   D2 trine and sic 2design zeros: Theorem 16: Exact qubit (d = 2) trine minimum g_4^{trine} = 9/16 (strictly exceeding
-- statement:
--   Theorem 16: Exact qubit (d = 2) trine minimum g_4^{trine} = 9/16 (strictly exceeding
--       gamma^{ONB}(2) = 0) and exact degree-2 annihilation g_2 = 0 for SIC-POVMs in d = 2, 3, 4, 5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.d2_trine_and_sic_2design_zeros` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L431-L439

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.d2_trine_and_sic_2design_zeros :
    let trineQ := legendreSeq (qNorm (-1) 2) 6
    let g4Trine := qMul (qNorm 4 3) (qAdd (qOfNat 1) (qMul (qOfNat 2) (listGetQ trineQ 4)))
    let g2Sic3 := qAdd (qOfNat 1) (qMul (qOfNat 8) (listGetQ (qSeqDim3 (qNorm 1 4) 2) 2))
    let g2Sic4 := qAdd (qOfNat 1) (qMul (qOfNat 15) (listGetQ (qSeqDim4 (qNorm 1 5) 2) 2))
    g4Trine == qNorm 9 16 ∧ g2Sic3 == qOfNat 0 ∧ g2Sic4 == qOfNat 0 := by sorry
