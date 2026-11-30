-- Prove2me | Theorems.hex_84.hex_dd.Thm_GlobalTheory_TwistDet_conjInt_coe
-- name    : GlobalTheory.TwistDet.conjInt_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:12:48.676291+00:00
-- url     : https://prove2.me/theorems/84dd5e7c-5b93-4a84-97e1-50e24213e41f
-- title:
--   Twist Det: conj Int coe
-- statement:
--   The Twist Det construction uses the conj Int coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPlaceOverMoveValCc.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPlaceOverMoveValCc.lean#L18-L18

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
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
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}

theorem GlobalTheory.TwistDet.conjInt_coe (x : 𝓞 D.host.E) : ((conjInt D x : 𝓞 D.host.E) : D.host.E) = D.host.conj (x : D.host.E) := by sorry
