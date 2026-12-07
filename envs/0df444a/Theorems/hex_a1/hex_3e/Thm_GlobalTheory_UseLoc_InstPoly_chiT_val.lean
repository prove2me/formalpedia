-- Prove2me | Theorems.hex_a1.hex_3e.Thm_GlobalTheory_UseLoc_InstPoly_chiT_val
-- name    : GlobalTheory.UseLoc.InstPoly.chiT_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:23:06.667171+00:00
-- url     : https://prove2.me/theorems/a13ea9d0-c06a-5a48-abd1-c9904f1ca761
-- title:
--   Inst Poly: chi T val
-- statement:
--   The Inst Poly construction uses the chi T val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L202-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L202-L215

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.InstPoly
open Polynomial
variable {D : D7} {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}
set_option maxHeartbeats 1000000

theorem GlobalTheory.UseLoc.InstPoly.chiT_val (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (θ : Br.G D.nbr i w hw →* (↥(OL C.LL))ˣ) (c : ℕ)
    (g : Br.G D.nbr i w hw) :
    ((chiT C θ c g : (↥(OL C.LL))ˣ) : ↥(OL C.LL)) =
      (((θ g : (↥(OL C.LL))ˣ) : ↥(OL C.LL)) *
        phiC C ((((chiU D.nd i 1)⁻¹ (decS D.nd w (Br.iota D.nbr i w hw g))) : (D.nd.O i)ˣ) : D.nd.O i)) *
      phiC C ((chiU D.nd i c (decS D.nd w (Br.iota D.nbr i w hw g)) : (D.nd.O i)ˣ) : D.nd.O i) := by sorry
