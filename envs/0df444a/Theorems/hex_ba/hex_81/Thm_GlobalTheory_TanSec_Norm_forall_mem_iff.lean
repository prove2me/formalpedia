-- Prove2me | Theorems.hex_ba.hex_81.Thm_GlobalTheory_TanSec_Norm_forall_mem_iff
-- name    : GlobalTheory.TanSec.Norm.forall_mem_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:45:23.374104+00:00
-- url     : https://prove2.me/theorems/ba816cb7-e0f0-561c-93d2-77261a4b43c3
-- title:
--   Norm: forall mem iff
-- statement:
--   The Norm construction uses the forall mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentFrameAtIntegralPoint.lean#L83-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentFrameAtIntegralPoint.lean#L83-L97

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtFieldPoint
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjective
import Definitions.hex_36.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtIntegralPoint
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TanSec GlobalTheory.TanSec.Norm
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.Conormal GlobalTheory.DualPull
open GlobalTheory.Twist (resM resM_resM resM_self app_resM resM_smul)

theorem GlobalTheory.TanSec.Norm.forall_mem_iff {K : Type} [CommRing K] (O : Subring K) {r n : ℕ} (A : Fin r → Fin n → O) (B : Fin n → Fin r → O)
    (h : ∀ l l', ∑ b, A l b * B b l' = if l = l' then 1 else 0) (d : Fin r → K) :
    (∀ b, ∑ l, d l * (A l b : K) ∈ O) ↔ ∀ l, d l ∈ O := by sorry
