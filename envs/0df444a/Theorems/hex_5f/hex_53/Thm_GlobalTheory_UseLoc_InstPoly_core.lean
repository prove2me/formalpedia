-- Prove2me | Theorems.hex_5f.hex_53.Thm_GlobalTheory_UseLoc_InstPoly_core
-- name    : GlobalTheory.UseLoc.InstPoly.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:19:48.109963+00:00
-- url     : https://prove2.me/theorems/5f5356ee-ca4c-5a1d-a01d-a9c5a82613ef
-- title:
--   Inst Poly: core
-- statement:
--   The Inst Poly construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L144-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L144-L166

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core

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
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.UseLoc.InstPoly.core {R O : Type} [CommRing R] [IsDomain R] [Infinite R] [CommRing O] [IsLocalRing O]
    (φ : O →+* R) (lam : R) (hφ : ∀ a ∈ IsLocalRing.maximalIdeal O, lam ∣ φ a) {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) O) (B : Matrix (Fin r) (Fin r) O) (χ : ℕ → O) (t : ℕ)
    (h : (A.map (IsLocalRing.residue O)).charpoly = (B.map (IsLocalRing.residue O)).charpoly *
      ∏ c ∈ Finset.Icc 1 t, (X - C (IsLocalRing.residue O (χ c))))
    (s : R) (hs : IsUnit s) (k : ℕ) :
    ∃ y, ((s • A.map φ).charpoly - (s • B.map φ).charpoly *
      ∏ c ∈ Finset.Icc 1 t, (X - C (s * φ (χ c)))).coeff k = lam * y := by sorry
