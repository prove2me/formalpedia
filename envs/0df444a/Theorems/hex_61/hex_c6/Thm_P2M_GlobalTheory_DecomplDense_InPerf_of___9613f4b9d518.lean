-- Prove2me | Theorems.hex_61.hex_c6.Thm_P2M_GlobalTheory_DecomplDense_InPerf_of___9613f4b9d518
-- name    : P2M_GlobalTheory_DecomplDense_InPerf_of___9613f4b9d518
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:31.874006+00:00
-- url     : https://prove2.me/theorems/61c6922c-38a9-56f3-9c13-ed36345f6b1e
-- title:
--   P2 M Global Theory Decompl Dense In Perf of   9613f4b9d518: P2 M Global Theory Decompl Dense In Perf of   9613f4b9d518
-- statement:
--   The P2 M Global Theory Decompl Dense In Perf of   9613f4b9d518 construction uses the P2 M Global Theory Decompl Dense In Perf of   9613f4b9d518 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisFixedTensorWittApproxFrobeniusPerfection.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisFixedTensorWittApproxFrobeniusPerfection.lean#L36-L36

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleEmbeddingFrobeniusGaloisCompatStatement
import Definitions.hex_11.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantApproxByEpsilonRootsClosureStatement
import Definitions.hex_ac.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsilonRootsMemFrobeniusPerfectionModStatement
import Definitions.hex_ac.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittApproxFrobeniusPerfection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
open GlobalTheory GlobalTheory.DecomplDense
variable {E R : Type} [CommRing E] [CommRing R] (ι : E →+* R) (φ : R →+* R) (p : ℕ)
variable {ι φ p}

theorem P2M_GlobalTheory_DecomplDense_InPerf_of___9613f4b9d518 (e : E) : InPerf ι φ p (ι e) := by sorry

alias «GlobalTheory».«DecomplDense».«InPerf».«of_ι» := P2M_GlobalTheory_DecomplDense_InPerf_of___9613f4b9d518
