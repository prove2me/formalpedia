-- Prove2me | Theorems.hex_9e.hex_83.Thm_GlobalTheory_TripInhab_isRepOf_twist
-- name    : GlobalTheory.TripInhab.isRepOf_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:57:31.587297+00:00
-- url     : https://prove2.me/theorems/9e836ecd-d1b3-51f2-8e5c-e9c3338d237c
-- title:
--   Trip Inhab: is Rep Of twist
-- statement:
--   The Trip Inhab construction uses the is Rep Of twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideEigenExport.lean#L44-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideEigenExport.lean#L44-L89

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_00.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
import Definitions.hex_de.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstTwistCharactersEqLadicCharactersAllReadingsStatement
import Definitions.hex_84.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistTripleEigenvectorInGoodPartStatement
import Definitions.hex_9f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmallRingElemOfFractionMapIntegral
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_a4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyFinOne
import Definitions.hex_61.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepERankOne
import Definitions.hex_72.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenExport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie NumberField IsDedekindDomain Polynomial
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TripInhab
open GlobalTheory.Triple GlobalTheory.EigTie
open GlobalTheory.GalChar (IsGal toQ inQ)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf GalE)
open GlobalTheory.TwistAbove (twGL)
variable {D : D7} {C : CharFrame D} {art : Neutral.B1.Ideles D.host.E →* GlobalTheory.HeckeGal.Gab D.host.E D.nd.Om}

theorem GlobalTheory.TripInhab.isRepOf_twist (ha : GlobalTheory.HeckeGal.IsGlobalArtin art) (hCS : CharSide D C) {i : D.ntw.Tw} {b : Bool}
    (ρ : Reading D.ntw i b) {π : D.naut.CG D.R.r} {r : GalE D →* GL (Fin D.R.r) (Qbar (D.ntw.l i))}
    (hr : IsGaloisRepOf D π (D.ntw.l i) ρ.ι r) {ν : GalE D →* (D.ntw.O0 i)ˣ} {n : _}
    (hν : IsGal art ρ.κ ρ.ι (shiftChar C) n ν) :
    IsRepOf D (D.ntw.l i) ρ.ι (D.naut.tw π D.naut.etaTinv) ((1 - (D.R.nV : ℝ)) / 2) (twGL (inQ ρ.κ ν) r) := by sorry
