-- Prove2me | Theorems.hex_d8.hex_ec.Thm_GlobalTheory_EigBasisExtend_isEigVec_iff
-- name    : GlobalTheory.EigBasisExtend.isEigVec_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:57:06.571989+00:00
-- url     : https://prove2.me/theorems/d8ec9bf8-307d-5517-9cbf-95e8363a60a9
-- title:
--   Eig Basis Extend: is Eig Vec iff
-- statement:
--   The Eig Basis Extend construction uses the is Eig Vec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbasisBaseChange.lean#L45-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbasisBaseChange.lean#L45-L65

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Matrix
open GlobalTheory GlobalTheory.EigBasisExtend

theorem GlobalTheory.EigBasisExtend.isEigVec_iff {R O : Type} [CommRing R] [CommRing O] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
    (act : OAct O G) (χ : O →+* R) {n : ℕ} {e : Fin n → (epsR R ⟶ G)} (he : IsLieBasis e)
    {A : O → Matrix (Fin n) (Fin n) R} (hA : ∀ a j, IsLieComb (A a j) e (e j ≫ act.act a))
    {c : Fin n → R} {w : epsR R ⟶ G} (hw : IsLieComb c e w) :
    EigenvectorLieDegree.IsEigVec act χ w ↔ ∀ a, c ᵥ* A a = χ a • c := by sorry
