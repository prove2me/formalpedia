-- Prove2me | Theorems.hex_bd.hex_20.Thm_GlobalTheory_FontaineAdmissible_fontaineProperties_all_places
-- name    : GlobalTheory.FontaineAdmissible.fontaineProperties_all_places
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:11:40.633512+00:00
-- url     : https://prove2.me/theorems/bd200819-8fcd-5ef2-9234-197d70fe67e3
-- title:
--   Fontaine Admissible: fontaine Properties all places
-- statement:
--   The Fontaine Admissible construction uses the fontaine Properties all places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontainePropertiesAllPlaces.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontainePropertiesAllPlaces.lean#L10-L12

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAtAll
import Definitions.hex_1a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontainePropertiesAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.FontaineAdmissible

theorem GlobalTheory.FontaineAdmissible.fontaineProperties_all_places : ∀ D : D7, Formalism.MainNotions.PairedCharacterCondition.FontaineAtPlacesOverL (D := D) := by sorry
