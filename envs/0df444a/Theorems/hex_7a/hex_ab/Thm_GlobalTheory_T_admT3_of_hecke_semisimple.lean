-- Prove2me | Theorems.hex_7a.hex_ab.Thm_GlobalTheory_T_admT3_of_hecke_semisimple
-- name    : GlobalTheory.T.admT3_of_hecke_semisimple
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:26:57.678953+00:00
-- url     : https://prove2.me/theorems/7aaba6b9-125f-5274-954e-16594934e4bf
-- title:
--   T: adm T3 of hecke semisimple
-- statement:
--   The T construction uses the adm T3 of hecke semisimple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmT3OfHeckeSemisimpleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmT3OfHeckeSemisimpleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmT3OfHeckeSemisimple
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmT3OfHeckeSemisimpleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LiftLeaf GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admT3_of_hecke_semisimple : ∀ (D : D7) (E : IntegralHeckeForms.XD D), IntegralHeckeForms.IsotypicPartsInternalDirectSum D.nexp E → IntegralHeckeForms.GroupAlgebraIntegrality D.nexp → D.nexp.sig_all → HkSS D → IntegralHeckeForms.GoodLatticePoints D.nexp := by sorry
