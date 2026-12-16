-- Prove2me | Theorems.hex_c7.hex_04.Thm_GlobalTheory_T_frobenius_kernel_primitive_de_rham_hodge
-- name    : GlobalTheory.T.frobenius_kernel_primitive_de_rham_hodge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:43:01.137073+00:00
-- url     : https://prove2.me/theorems/c704d671-e4dd-5f28-8117-81ee1e1f2321
-- title:
--   T: frobenius kernel primitive de rham hodge
-- statement:
--   The T construction uses the frobenius kernel primitive de rham hodge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusKernelPrimitiveDeRhamHodgeStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusKernelPrimitiveDeRhamHodgeStatement.lean#L12-L13

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelPrimitiveDeRhamHodge
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_e4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelPrimitiveDeRhamHodgeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.AbDual
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_kernel_primitive_de_rham_hodge : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (hk : (p : k) = 0) (A : Over (Sp k)) [GrpObj A], IsAbelianScheme A → ∀ c : primDR A, frobDR p k hk A c = 0 → c ∈ PrimitiveSubmodule A := by sorry
