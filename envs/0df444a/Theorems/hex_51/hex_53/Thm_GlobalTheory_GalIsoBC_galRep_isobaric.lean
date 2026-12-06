-- Prove2me | Theorems.hex_51.hex_53.Thm_GlobalTheory_GalIsoBC_galRep_isobaric
-- name    : GlobalTheory.GalIsoBC.galRep_isobaric
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:24:29.179365+00:00
-- url     : https://prove2.me/theorems/51530ad4-4ae7-5ccc-bcc3-34b4648bfadc
-- title:
--   Gal Iso BC: gal Rep isobaric
-- statement:
--   The Gal Iso BC construction uses the gal Rep isobaric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisRepBaseChange.lean#L163-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisRepBaseChange.lean#L163-L186

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepTwistStatement
import Definitions.hex_05.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightLocalisationRegularAlgebraicStatement
import Definitions.hex_49.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepMultisetJumpsStatement
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChange
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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

theorem GlobalTheory.GalIsoBC.galRep_isobaric : ∀ D : D7, SumRepresentations.tie0 D → SumRepresentations.adm2 D → ∀ (i : D.nd.Loc) (P : D.naut.AV i) (Pa : List (Formalism.BasicNotions.Part D.naut.CG)), IsBCV D.nd D.naut i P Pa → ∃ ρ : GE D.nd →* GL (Fin D.R.nV) (Qbar (D.nd.l i)), (SumRepresentations.At.ContQ D.nd i ρ ∧ IsSSRep ρ ∧ (∀ w, D.naut.wdOf i ρ w = D.naut.lpTw (isoLoc D.nd D.naut Pa w) ((1 - (D.R.nV : ℝ)) / 2)) ∧ ∀ w ∈ placesOver D.host.E (D.nd.l i), D.naut.IsdRW i ρ w ∧ ∀ τ, InducesW D.nd i τ w → (D.naut.jumpsW i ρ τ).map (fun n : ℤ => (n : ℂ)) = (D.naut.infWt i ((D.naut.iotaQC i).toRingHom.comp τ)).map (fun z => -z + ((D.R.nV : ℂ) - 1) / 2)) := by sorry
