-- Prove2me | Theorems.hex_d7.hex_93.Thm_GlobalTheory_TwistDet_normV_conj
-- name    : GlobalTheory.TwistDet.normV_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:30:58.214872+00:00
-- url     : https://prove2.me/theorems/d793d632-dec8-5554-9c63-c515a94065c3
-- title:
--   Twist Det: norm V conj
-- statement:
--   The Twist Det construction uses the norm V conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPlaceOverMoveValCc.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPlaceOverMoveValCc.lean#L54-L60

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

theorem GlobalTheory.TwistDet.normV_conj {P P' : PlE D.host} (h : IsConjPl D.host P P') : normV P' = normV P := by sorry
