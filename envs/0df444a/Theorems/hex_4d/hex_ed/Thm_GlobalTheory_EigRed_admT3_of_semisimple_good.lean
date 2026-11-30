-- Prove2me | Theorems.hex_4d.hex_ed.Thm_GlobalTheory_EigRed_admT3_of_semisimple_good
-- name    : GlobalTheory.EigRed.admT3_of_semisimple_good
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:01:30.846046+00:00
-- url     : https://prove2.me/theorems/4dedd1cd-1653-5cbf-aaea-3f74b7338d9d
-- title:
--   Eig Red: adm T3 of semisimple good
-- statement:
--   The Eig Red construction uses the adm T3 of semisimple good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmT3OfHeckeSemisimple.lean#L12-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmT3OfHeckeSemisimple.lean#L12-L44

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_87.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentImageStableOfEquivariant
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmT3OfHeckeSemisimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LiftLeaf GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.EigRed
open Formalism.MainNotions.IntegralHeckeForms

theorem GlobalTheory.EigRed.admT3_of_semisimple_good : ∀ (D : D7) (E : IntegralHeckeForms.XD D), IntegralHeckeForms.IsotypicPartsInternalDirectSum D.nexp E → IntegralHeckeForms.GroupAlgebraIntegrality D.nexp → D.nexp.sig_all → HkSS D → IntegralHeckeForms.GoodLatticePoints D.nexp := by sorry
