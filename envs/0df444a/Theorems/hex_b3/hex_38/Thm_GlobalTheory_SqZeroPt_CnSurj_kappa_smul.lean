-- Prove2me | Theorems.hex_b3.hex_38.Thm_GlobalTheory_SqZeroPt_CnSurj_kappa_smul
-- name    : GlobalTheory.SqZeroPt.CnSurj.kappa_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:55:33.84321+00:00
-- url     : https://prove2.me/theorems/b338c05f-e288-51b1-aa96-4a611cbec6b1
-- title:
--   Cn Surj: kappa smul
-- statement:
--   The Cn Surj construction uses the kappa smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiInjectiveCriterion.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiInjectiveCriterion.lean#L16-L23

import Mathlib
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_75.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiInjectiveCriterion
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroPt GlobalTheory.SqZeroPt.CnSurj

theorem GlobalTheory.SqZeroPt.CnSurj.kappa_smul (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M]
    [Module Oᵐᵒᵖ M] [IsCentralScalar O M] (r : Γ(Sp O, ⊤))
    (s : Γ(GlobalTheory.Conormal.conormal (GlobalTheory.LieVB.sec (zeroSec O M)), ⊤)) :
    kappa O M (r • s) = toO O r • kappa O M s := by sorry
