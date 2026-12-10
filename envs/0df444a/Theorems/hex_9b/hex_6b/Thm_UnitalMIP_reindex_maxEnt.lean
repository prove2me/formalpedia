-- Prove2me | Theorems.hex_9b.hex_6b.Thm_UnitalMIP_reindex_maxEnt
-- name    : UnitalMIP.reindex_maxEnt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:32:42.622434+00:00
-- url     : https://prove2.me/theorems/9b6bfda3-6ab3-5f34-9ef9-44aacf21e883
-- title:
--   Lemma `UnitalMIP.reindex_maxEnt`
-- statement:
--   The Lean lemma `UnitalMIP.reindex_maxEnt`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   Matrix.reindex (e.prodCongr e) (e.prodCongr e) (maxEnt ι) = maxEnt ι'
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.reindex_maxEnt {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') : Matrix.reindex (e.prodCongr e) (e.prodCongr e) (maxEnt ι) = maxEnt ι' := by sorry
