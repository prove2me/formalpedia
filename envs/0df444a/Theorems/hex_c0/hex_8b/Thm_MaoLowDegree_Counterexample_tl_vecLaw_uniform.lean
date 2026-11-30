-- Prove2me | Theorems.hex_c0.hex_8b.Thm_MaoLowDegree_Counterexample_tl_vecLaw_uniform
-- name    : MaoLowDegree.Counterexample.tl_vecLaw_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:18:31.813129+00:00
-- url     : https://prove2.me/theorems/c08b8222-c798-4af7-b6e6-340158b5f749
-- title:
--   Wise independence gives exactly uniform small marginals
-- statement:
--   Let $v_1,\dots,v_n\in\mathbb F_2^K$ be such that every $2D$ of them are linearly independent. Then under the planted law with vertex vectors $v$ (uniform alternating form, uniform relabeling), every set of at most $D$ edges carries the exactly uniform marginal: each pattern on $S$ has probability $2^{-|S|}$.
--
--   This is Proposition 2.6 for arbitrary vertex vectors: the endpoint vectors of the selected edges are independent, so the restriction of a uniform alternating form to their span is uniform.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, Proposition 2.6, pp.10-11

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_vecLaw_uniform {n K : ℕ} (v : Fin n → Vec K) (D : ℕ)
    (hv : WiseIndependent v (2 * D)) : MarginalUniform (vecLaw v) D := by sorry

end MaoLowDegree.Counterexample
