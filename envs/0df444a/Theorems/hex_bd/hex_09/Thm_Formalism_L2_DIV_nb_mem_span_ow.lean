-- Prove2me | Theorems.hex_bd.hex_09.Thm_Formalism_L2_DIV_nb_mem_span_ow
-- name    : Formalism.L2.DIV.nb_mem_span_ow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:43:06.616299+00:00
-- url     : https://prove2.me/theorems/bd097c74-a8d2-5f6e-84cf-1f24026e49b3
-- title:
--   DIV: nb mem span ow
-- statement:
--   The DIV construction uses the nb mem span ow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L97-L100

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
variable {K : Type} [Field K] [NumberField K]
local notation "Ow" => Formalism.L2.Col.Ow

theorem Formalism.L2.DIV.nb_mem_span_ow {V : Type} [AddCommGroup V] [Module (𝓞 K) V] (w : HeightOneSpectrum (𝓞 K)) [Module (Ow w) V]
    [IsScalarTower (𝓞 K) (Ow w) V] (T : Set V) (x : V) :
    x ∈ Submodule.span (Ow w) T ↔ x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Submodule.span (𝓞 K) T) := by sorry
