-- Prove2me | Theorems.hex_ab.hex_a7.Thm_Formalism_L2_DIV_nb_rowAct_smul
-- name    : Formalism.L2.DIV.nb_rowAct_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:12:47.234262+00:00
-- url     : https://prove2.me/theorems/aba72a6f-0fa4-58c2-99a6-8ff55a97c2b2
-- title:
--   DIV: nb row Act smul
-- statement:
--   The DIV construction uses the nb row Act smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L180-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L180-L198

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.nb_rowAct_smul (c : K) (A : Matrix (Fin n) (Fin n) K) (ν : Fin n → ℕ) (f : MvPolynomial (Fin n × Fin n) K)
    (hf : f ∈ Formalism.GradedWeylDivisibility.dualWeyl K n n ν) :
    Formalism.GradedWeylDivisibility.rowAct K (c • A) f = c ^ (∑ t, ν t) • Formalism.GradedWeylDivisibility.rowAct K A f := by sorry
