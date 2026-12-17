-- Prove2me | Theorems.hex_98.hex_c7.Thm_GlobalTheory_T_mem_primitiveDeRhamCohomology_of_additive_periods
-- name    : GlobalTheory.T.mem_primitiveDeRhamCohomology_of_additive_periods
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:06:37.898829+00:00
-- url     : https://prove2.me/theorems/98c76652-2d04-500e-ba29-ea32b91e4140
-- title:
--   T: mem primitive De Rham Cohomology of additive periods
-- statement:
--   The T construction uses the mem primitive De Rham Cohomology of additive periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemPrimitiveDeRhamCohomologyOfAdditivePeriodsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemPrimitiveDeRhamCohomologyOfAdditivePeriodsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_58.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPrimitiveDeRhamCohomologyOfAdditivePeriods
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPrimitiveDeRhamCohomologyOfAdditivePeriodsStatement
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_primitiveDeRhamCohomology_of_additive_periods : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ (c : FirstDeRham (str A)) (p : u.Λ →+ ℂ), IsPer u.ex u.Λ (cmp1 (str A) c) p → c ∈ primDR A := by sorry
