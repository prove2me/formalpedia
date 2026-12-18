-- Prove2me | Theorems.hex_84.hex_2c.Thm_P2M_GlobalTheory_OpenOmega_cn__apply_51f91a1d6a99
-- name    : P2M_GlobalTheory_OpenOmega_cn__apply_51f91a1d6a99
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:56:19.732945+00:00
-- url     : https://prove2.me/theorems/842cfe9d-4fe9-567e-ad14-c3f8ef82c870
-- title:
--   P2 M Global Theory Open Omega cn  apply 51f91a1d6a99: P2 M Global Theory Open Omega cn  apply 51f91a1d6a99
-- statement:
--   The P2 M Global Theory Open Omega cn  apply 51f91a1d6a99 construction uses the P2 M Global Theory Open Omega cn  apply 51f91a1d6a99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpOverFstComp.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpOverFstComp.lean#L70-L71

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_75.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiInjectiveCriterion
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.OpenOmega
variable {p : ℕ} {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {GG : PDivGroup p R}

theorem P2M_GlobalTheory_OpenOmega_cn__apply_51f91a1d6a99 (θ : TorsionMap G GG) (n : ℕ) (hs : PtSurj θ n) (w : Wmod G) :
    cnθ θ n hs w = Phi (univPt θ n hs).1 (univPt_spec θ n hs).1 w := by sorry

alias «GlobalTheory».«OpenOmega».«cnθ_apply» := P2M_GlobalTheory_OpenOmega_cn__apply_51f91a1d6a99
