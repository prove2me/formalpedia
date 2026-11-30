-- Prove2me | Theorems.hex_8a.hex_ca.Thm_GlobalTheory_ResConjTriv_auxiliaryCharacter_complexConj_invariant
-- name    : GlobalTheory.ResConjTriv.auxiliaryCharacter_complexConj_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:15:09.264587+00:00
-- url     : https://prove2.me/theorems/8acaa08b-e414-540d-94d8-a070c8bcf24d
-- title:
--   Res Conj Triv: auxiliary Character complex Conj invariant
-- statement:
--   The Res Conj Triv construction uses the auxiliary Character complex Conj invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAndResidualTrivComplexConj.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAndResidualTrivComplexConj.lean#L28-L29

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAndResidualTrivComplexConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ResConjTriv
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)

theorem GlobalTheory.ResConjTriv.auxiliaryCharacter_complexConj_invariant (i : X.Tw) (g : GE N) : eps0 X i (GlobalTheory.TwistDet.cConj X g) = eps0 X i g := by sorry
