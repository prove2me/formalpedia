-- Prove2me | Theorems.hex_67.hex_08.Thm_UnitalMIP_maxEnt_isDensityMatrix
-- name    : UnitalMIP.maxEnt_isDensityMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:34:14.937212+00:00
-- url     : https://prove2.me/theorems/6708e166-61b4-57e3-9195-fe218ce49df6
-- title:
--   Lemma `UnitalMIP.maxEnt_isDensityMatrix`
-- statement:
--   The Lean lemma `UnitalMIP.maxEnt_isDensityMatrix`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   QAlgorithms.IsDensityMatrix (maxEnt ι)
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.maxEnt_isDensityMatrix (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : QAlgorithms.IsDensityMatrix (maxEnt ι) := by sorry
