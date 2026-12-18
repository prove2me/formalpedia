-- Prove2me | Theorems.hex_c7.hex_1c.Thm_P2M_GlobalTheory_OpenOmega_cn__surjective_4b36cea634d3
-- name    : P2M_GlobalTheory_OpenOmega_cn__surjective_4b36cea634d3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:10:54.861237+00:00
-- url     : https://prove2.me/theorems/c71c45e9-c4af-5632-a40f-1402956e4df9
-- title:
--   P2 M Global Theory Open Omega cn  surjective 4b36cea634d3: P2 M Global Theory Open Omega cn  surjective 4b36cea634d3
-- statement:
--   The P2 M Global Theory Open Omega cn  surjective 4b36cea634d3 construction uses the P2 M Global Theory Open Omega cn  surjective 4b36cea634d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentTorsionMapSurjective.lean#L18-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentTorsionMapSurjective.lean#L18-L44

import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_0d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionMapSurjective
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
open GlobalTheory.OpenOmega
open GlobalTheory GlobalTheory.OpenOmega

theorem P2M_GlobalTheory_OpenOmega_cn__surjective_4b36cea634d3 : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (GG : PDivGroup p R) (θ : TorsionMap G GG) (n : ℕ) (hs : PtSurj θ n), (∀ (M : Type) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (z z' : TM R M ⟶ G) (h : zeroSec R M ≫ z = η[G]) (h' : zeroSec R M ≫ z' = η[G]), (∀ w, Phi z h w = Phi z' h' w) → z = z') → SpecProp θ n hs → Function.Surjective (cnθ θ n hs) := by sorry

alias «GlobalTheory».«OpenOmega».«cnθ_surjective» := P2M_GlobalTheory_OpenOmega_cn__surjective_4b36cea634d3
