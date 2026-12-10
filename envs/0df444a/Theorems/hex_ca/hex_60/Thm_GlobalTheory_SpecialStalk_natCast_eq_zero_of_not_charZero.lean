-- Prove2me | Theorems.hex_ca.hex_60.Thm_GlobalTheory_SpecialStalk_natCast_eq_zero_of_not_charZero
-- name    : GlobalTheory.SpecialStalk.natCast_eq_zero_of_not_charZero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:02:18.82989+00:00
-- url     : https://prove2.me/theorems/ca60b9d3-6582-5c6a-a24a-3e3fd5bd3c96
-- title:
--   Special Stalk: nat Cast eq zero of not char Zero
-- statement:
--   The Special Stalk construction uses the nat Cast eq zero of not char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingOfMinimal.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingOfMinimal.lean#L12-L28

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_2c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingOfMinimal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open GlobalTheory GlobalTheory.SpecialStalk

theorem GlobalTheory.SpecialStalk.natCast_eq_zero_of_not_charZero {V k : Type} [CommRing V] [IsLocalRing V] [Field k] (φ : V →+* k) {p : ℕ}
    (hp : p.Prime) (hV : (p : V) ∈ maximalIdeal V) (hk : ¬ CharZero k) : (p : k) = 0 := by sorry
