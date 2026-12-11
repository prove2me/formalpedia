-- Prove2me | Theorems.hex_63.hex_e8.Thm_TaoFinitaryISP_lemma4_i
-- name    : TaoFinitaryISP.lemma4_i
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:05:42.730259+00:00
-- url     : https://prove2.me/theorems/63e8b7f6-7e88-56c0-9cbe-a171cb5f154c
-- title:
--   Lemma 4 (i): finitely many unit vectors are jointly tight
-- statement:
--   If $F$ is a growth function and $v_1,\dots,v_m$ are unit vectors in $\ell^2(\mathbf N)$, there is a sequence $0<N_1<N_2<\cdots$ such that every $v_i$ is $F,N_1,N_2,\dots$-tight.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem (blog post, 29 June 2010), https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Lemma 4 (i)

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

theorem lemma4_i (F : ℕ → ℕ) (hF : IsGrowthFunction F) (m : ℕ) (vs : Fin m → L2)
    (hvs : ∀ i, ‖vs i‖ = 1) :
    ∃ N : ℕ → ℕ, IsIncSeq N ∧ ∀ i, IsSeqTight F N (fun j => vs i j) := by sorry

end TaoFinitaryISP
