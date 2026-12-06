-- Prove2me | Theorems.hex_9d.hex_ff.Thm_GlobalTheory_TwistGood_ramExactly_conj
-- name    : GlobalTheory.TwistGood.ramExactly_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:52:31.094235+00:00
-- url     : https://prove2.me/theorems/9dff0231-2a0c-569b-a614-0b2def428a74
-- title:
--   Twist Good: ram Exactly conj
-- statement:
--   The Twist Good construction uses the ram Exactly conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistingCharacterAdmissibleGaloisTwistGood.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistingCharacterAdmissibleGaloisTwistGood.lean#L19-L45

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationComapLtOne
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_e7.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinPullbackIsGoodTwistOfAnticyclotomicTameStatement
import Definitions.hex_e7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenPlacesAdmissibleGoodSetupStatement
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Theorems.hex_d5.hex_82.Thm_GlobalTheory_AntiRam_ramExactly_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistGood

theorem GlobalTheory.TwistGood.ramExactly_conj {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N) {M : Type} [CommGroup M]
    (ψ : G D.host.E N.Om →* M) (Q : Set (Pl D.host.E)) (hA : AntiHom X.cc ψ) (hR : RamExactly ψ Q) :
    ∀ P ∈ Q, ∀ P' : Pl D.host.E, IsConjPl D.host P P' → P' ∈ Q := by sorry
