-- Prove2me | Theorems.hex_7a.hex_98.Thm_GlobalTheory_UseLoc_InstPoly_charpoly_smul_unit
-- name    : GlobalTheory.UseLoc.InstPoly.charpoly_smul_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:19:37.799667+00:00
-- url     : https://prove2.me/theorems/7a984ae4-cc7b-5cbc-abe5-2373f9b555e9
-- title:
--   Inst Poly: charpoly smul unit
-- statement:
--   The Inst Poly construction uses the charpoly smul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L11-L23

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

theorem GlobalTheory.UseLoc.InstPoly.charpoly_smul_unit {R : Type} [CommRing R] [IsDomain R] [Infinite R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) {c : R} (hc : IsUnit c) :
    (c • M).charpoly = M.charpoly.scaleRoots c := by sorry
