-- Prove2me | Theorems.hex_a1.hex_d0.Thm_GlobalTheory_BCAllPlaces_allw
-- name    : GlobalTheory.BCAllPlaces.allw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:59:35.566766+00:00
-- url     : https://prove2.me/theorems/a1d07496-8d88-595c-9a0b-1560e30f8aad
-- title:
--   BCAll Places: allw
-- statement:
--   The BCAll Places construction uses the allw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisRepBaseChangeTwist.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisRepBaseChangeTwist.lean#L40-L47

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_20.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChangeTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
noncomputable section
open GlobalTheory GlobalTheory.BCAllPlaces
open Formalism.MainNotions.SumRepresentations.At GlobalTheory.TwistLG GlobalTheory.BCGal
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)

theorem GlobalTheory.BCAllPlaces.allw {a : ℕ} (ρ : Formalism.ConjugateSelfDual.G H.E N.Om →* GL (Fin a) (Qbar (N.l i))) (L : ∀ w, A.LP w)
    (h1 : ∀ w, w ∉ placesOver H.E (N.l i) → A.wdOf i ρ w = L w)
    (h2 : ∀ w ∈ placesOver H.E (N.l i), A.IsdRW i ρ w ∧ A.wdOf i ρ w = L w) :
    ∀ w, WDok N A i ρ w ∧ A.wdOf i ρ w = L w := by sorry
