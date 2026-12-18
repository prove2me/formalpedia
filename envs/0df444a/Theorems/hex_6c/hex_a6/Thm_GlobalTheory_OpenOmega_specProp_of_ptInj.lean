-- Prove2me | Theorems.hex_6c.hex_a6.Thm_GlobalTheory_OpenOmega_specProp_of_ptInj
-- name    : GlobalTheory.OpenOmega.specProp_of_ptInj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:31:29.049655+00:00
-- url     : https://prove2.me/theorems/6ca60723-ed61-5a1a-a444-98b00e0e9c0b
-- title:
--   Open Omega: spec Prop of pt Inj
-- statement:
--   The Open Omega construction uses the spec Prop of pt Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecPropertyOfTorsionBijective.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecPropertyOfTorsionBijective.lean#L24-L38

import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_37.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSqZeroNaturality
import Definitions.hex_58.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityModule
import Definitions.hex_19.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPropertyOfTorsionBijective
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

theorem GlobalTheory.OpenOmega.specProp_of_ptInj : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (GG : PDivGroup p R) (θ : TorsionMap G GG) (n : ℕ) (hs : PtSurj θ n), PtInj θ n → SpecProp θ n hs := by sorry
