-- Prove2me | Theorems.hex_b1.hex_a1.Thm_GlobalTheory_TwistDet_IsSub_erase
-- name    : GlobalTheory.TwistDet.IsSub.erase
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:41:47.11317+00:00
-- url     : https://prove2.me/theorems/b1a14909-e876-50a5-8052-f877bd72f8f9
-- title:
--   Is Sub: erase
-- statement:
--   The Is Sub construction uses the erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubgroupIsUnit.lean#L232-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubgroupIsUnit.lean#L232-L245

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.AntiRamConj
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
open Classical

theorem GlobalTheory.TwistDet.IsSub.erase {ι : Type} {P : ι → PlE D.host} {J : Finset ι} {Q : Finset (PlE D.host)} {q : ι} (hq : q ∉ J)
    (h : IsSub P (insert q J) Q) (hP : ∀ q q', Over (P q) (P q') → q = q') {v v' : PlE D.host} (hv : Over (P q) v)
    (hc : IsConjPl D.host v v') : IsSub P J ((Q.erase v).erase v') := by sorry
