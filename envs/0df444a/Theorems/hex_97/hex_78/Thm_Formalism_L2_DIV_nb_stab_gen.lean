-- Prove2me | Theorems.hex_97.hex_78.Thm_Formalism_L2_DIV_nb_stab_gen
-- name    : Formalism.L2.DIV.nb_stab_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:43:41.809883+00:00
-- url     : https://prove2.me/theorems/9778644a-5c45-5970-9a59-dbed6258eb1f
-- title:
--   DIV: nb stab gen
-- statement:
--   The DIV construction uses the nb stab gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L144-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L144-L156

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

theorem Formalism.L2.DIV.nb_stab_gen (R : Type) [CommRing R] [Algebra R K] (lam : ι → DomWeight n)
    (M : ι → Submodule R (MvPolynomial (Fin n × Fin n) K)) (g : ι → GL (Fin n) K)
    (h : ∀ τ, ∀ f ∈ M τ, sqAct K n (lam τ) (g τ) f ∈ M τ) (x : Pol K ι n) (hx : x ∈ Formalism.GradedWeylDivisibility.tensorLat R K M) :
    actP lam g x ∈ Formalism.GradedWeylDivisibility.tensorLat R K M := by sorry
