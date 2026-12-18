-- Prove2me | Theorems.hex_72.hex_ba.Thm_GlobalTheory_T_spec_property_of_torsion_bijective
-- name    : GlobalTheory.T.spec_property_of_torsion_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:49:52.858132+00:00
-- url     : https://prove2.me/theorems/72bad18b-1eb4-57cf-a388-efce0150157d
-- title:
--   T: spec property of torsion bijective
-- statement:
--   The T construction uses the spec property of torsion bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecPropertyOfTorsionBijectiveStatement.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecPropertyOfTorsionBijectiveStatement.lean#L21-L22

import Mathlib
import Definitions.hex_19.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPropertyOfTorsionBijective
import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_37.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSqZeroNaturality
import Definitions.hex_58.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityModule
import Definitions.hex_4b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPropertyOfTorsionBijectiveStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.spec_property_of_torsion_bijective : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (GG : PDivGroup p R) (θ : TorsionMap G GG) (n : ℕ) (hs : PtSurj θ n), PtInj θ n → SpecProp θ n hs := by sorry
