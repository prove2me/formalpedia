-- Prove2me | Theorems.hex_4b.hex_ce.Thm_GlobalTheory_UseLoc_InstPoly_natDegree_blk
-- name    : GlobalTheory.UseLoc.InstPoly.natDegree_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:22:47.762807+00:00
-- url     : https://prove2.me/theorems/4bce48ca-88a6-5bc5-9834-b17150b1846f
-- title:
--   Inst Poly: nat Degree blk
-- statement:
--   The Inst Poly construction uses the nat Degree blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L33-L37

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

theorem GlobalTheory.UseLoc.InstPoly.natDegree_blk {R : Type} [CommRing R] [Nontrivial R] {r : ℕ} (B : Matrix (Fin r) (Fin r) R)
    (a : ℕ → R) (t : ℕ) : (B.charpoly * ∏ c ∈ Finset.Icc 1 t, (X - C (a c))).natDegree = r + t := by sorry
