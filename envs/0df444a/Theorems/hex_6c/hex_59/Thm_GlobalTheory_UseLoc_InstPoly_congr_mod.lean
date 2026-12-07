-- Prove2me | Theorems.hex_6c.hex_59.Thm_GlobalTheory_UseLoc_InstPoly_congr_mod
-- name    : GlobalTheory.UseLoc.InstPoly.congr_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:22:19.462491+00:00
-- url     : https://prove2.me/theorems/6c59b9c2-5a3e-5cd0-976f-36d12691b686
-- title:
--   Inst Poly: congr mod
-- statement:
--   The Inst Poly construction uses the congr mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L44-L56

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.UseLoc.InstPoly.congr_mod {O S : Type} [CommRing O] [IsLocalRing O] [CommRing S] (f : O →+* S)
    (hf : ∀ a ∈ IsLocalRing.maximalIdeal O, f a = 0) {n r : ℕ} (A : Matrix (Fin n) (Fin n) O)
    (B : Matrix (Fin r) (Fin r) O) (χ : ℕ → O) (t : ℕ)
    (h : (A.map (IsLocalRing.residue O)).charpoly = (B.map (IsLocalRing.residue O)).charpoly *
      ∏ c ∈ Finset.Icc 1 t, (X - C (IsLocalRing.residue O (χ c)))) :
    A.charpoly.map f = (B.charpoly * ∏ c ∈ Finset.Icc 1 t, (X - C (χ c))).map f := by sorry
