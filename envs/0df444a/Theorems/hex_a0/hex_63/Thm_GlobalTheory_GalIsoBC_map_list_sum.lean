-- Prove2me | Theorems.hex_a0.hex_63.Thm_GlobalTheory_GalIsoBC_map_list_sum
-- name    : GlobalTheory.GalIsoBC.map_list_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:24:11.538657+00:00
-- url     : https://prove2.me/theorems/a06368e6-dbd4-51b9-9b35-08b44aa758ac
-- title:
--   Gal Iso BC: map list sum
-- statement:
--   The Gal Iso BC construction uses the map list sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisRepBaseChange.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisRepBaseChange.lean#L67-L70

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepTwistStatement
import Definitions.hex_05.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightLocalisationRegularAlgebraicStatement
import Definitions.hex_49.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepMultisetJumpsStatement
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChange
import Theorems.hex_ed.hex_94.Thm_GlobalTheory_BCGal_AwayRep_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_Realised_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.GalIsoBC

theorem GlobalTheory.GalIsoBC.map_list_sum {α γ : Type*} (h : α → γ) :
    ∀ L : List (Multiset α), L.sum.map h = (L.map fun x => x.map h).sum
  := by sorry
