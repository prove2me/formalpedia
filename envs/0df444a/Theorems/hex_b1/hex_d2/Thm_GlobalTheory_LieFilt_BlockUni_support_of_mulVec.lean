-- Prove2me | Theorems.hex_b1.hex_d2.Thm_GlobalTheory_LieFilt_BlockUni_support_of_mulVec
-- name    : GlobalTheory.LieFilt.BlockUni.support_of_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:57:28.942387+00:00
-- url     : https://prove2.me/theorems/b1d2eb8a-d252-57d3-9076-8fbfd2e48238
-- title:
--   Block Uni: support of mul Vec
-- statement:
--   The Block Uni construction uses the support of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMatrixRestriction.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMatrixRestriction.lean#L21-L42

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_52.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMatrixRestriction
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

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
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.LieFilt

theorem GlobalTheory.LieFilt.BlockUni.support_of_mulVec {κ R : Type} [Fintype κ] [CommRing R] {bl : κ → ℕ} {Q : Matrix κ κ R}
    (hQ : BlockUni bl Q) {y x : κ → R} (h : Q.mulVec y = x) {k : ℕ} (hx : ∀ z, k < bl z → x z = 0) :
    (∀ z, k < bl z → y z = 0) ∧ ∀ z, bl z = k → y z = x z := by sorry
