-- Prove2me | Theorems.hex_6e.hex_1e.Thm_P2M_GlobalTheory_NullOverS_topBasis_c_i__3ade1f693690
-- name    : P2M_GlobalTheory_NullOverS_topBasis_c_i__3ade1f693690
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:37.002545+00:00
-- url     : https://prove2.me/theorems/6e1ec355-a489-5165-a276-7bc5ee7d6690
-- title:
--   P2 M Global Theory Null Over S top Basis c i  3ade1f693690: P2 M Global Theory Null Over S top Basis c i  3ade1f693690
-- statement:
--   The P2 M Global Theory Null Over S top Basis c i  3ade1f693690 construction uses the P2 M Global Theory Null Over S top Basis c i  3ade1f693690 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NullPowerSeriesOfNullAinfMul.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NullPowerSeriesOfNullAinfMul.lean#L26-L30

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_84.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfUnitBoundedTeichmullerFlatDenominatorsStatement
import Definitions.hex_64.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMemIdealPowOfXPowMulMemStatement
import Definitions.hex_47.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NullPowerSeriesOfNullAinfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
open GlobalTheory GlobalTheory.NullOverS

theorem P2M_GlobalTheory_NullOverS_topBasis_c_i__3ade1f693690 {S A ι : Type} [CommRing S] [CommRing A] {s : S →+* A} {I : Ideal S}
    (TB : TopBasis s I ι) (a : S) : TB.c TB.i₀ (s a) = a := by sorry

alias «GlobalTheory».«NullOverS».«topBasis_c_i₀» := P2M_GlobalTheory_NullOverS_topBasis_c_i__3ade1f693690
