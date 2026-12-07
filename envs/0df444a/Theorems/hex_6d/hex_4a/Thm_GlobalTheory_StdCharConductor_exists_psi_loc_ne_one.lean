-- Prove2me | Theorems.hex_6d.hex_4a.Thm_GlobalTheory_StdCharConductor_exists_psi_loc_ne_one
-- name    : GlobalTheory.StdCharConductor.exists_psi_loc_ne_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:36.847622+00:00
-- url     : https://prove2.me/theorems/6d4a3673-79ca-5bd0-8fdb-bf79557408d4
-- title:
--   Std Char Conductor: exists psi loc ne one
-- statement:
--   The Std Char Conductor construction uses the exists psi loc ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPsiLocNeOne.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPsiLocNeOne.lean#L32-L38

import Mathlib
import Definitions.hex_b8.hex_d9.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_RapidDecayFamilies_WhittakerVanishingImpliesZero
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep Formalism.UG
open GlobalTheory GlobalTheory.StdCharConductor
variable (E : Type) [Field E] [NumberField E]
variable {E}

theorem GlobalTheory.StdCharConductor.exists_psi_loc_ne_one (w : HeightOneSpectrum (𝓞 E)) :
    ∃ y : w.adicCompletion E, psi E (sFin E (sLoc E w y)) ≠ 1 := by sorry
