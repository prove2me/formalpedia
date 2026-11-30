-- Prove2me | Theorems.hex_62.hex_1e.Thm_GlobalTheory_UnramifiedClasses_isLocallyConstant_mkQ
-- name    : GlobalTheory.UnramifiedClasses.isLocallyConstant_mkQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:39:59.225867+00:00
-- url     : https://prove2.me/theorems/621ec2ec-1782-516a-b9d3-77ccf1d6ad2f
-- title:
--   Unramified Classes: is Locally Constant mk Q
-- statement:
--   The Unramified Classes construction uses the is Locally Constant mk Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfLocallyConstant.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfLocallyConstant.lean#L39-L49

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_5f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGenerator
import Definitions.hex_74.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
open GlobalTheory GlobalTheory.UnramifiedClasses

theorem GlobalTheory.UnramifiedClasses.isLocallyConstant_mkQ {X : Type} [TopologicalSpace X] {O V : Type} [CommRing O]
    [AddCommGroup V] [Module O V] [TopologicalSpace V] [ContinuousAdd V] (T : Submodule O V)
    (hT : IsOpen (T : Set V)) (f : X → V) (hf : Continuous f) :
    IsLocallyConstant (fun x => T.mkQ (f x)) := by sorry
