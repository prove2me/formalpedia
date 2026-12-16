-- Prove2me | Theorems.hex_92.hex_02.Thm_GlobalTheory_T_mem_span_sup_pow_of_forall_complete_dvr_local_test
-- name    : GlobalTheory.T.mem_span_sup_pow_of_forall_complete_dvr_local_test
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:53:40.840568+00:00
-- url     : https://prove2.me/theorems/92028bb9-a5dc-5b12-bfe6-bc8bc380e0b3
-- title:
--   T: mem span sup pow of forall complete dvr local test
-- statement:
--   The T construction uses the mem span sup pow of forall complete dvr local test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanSupPowOfForallCompleteDvrLocalTestStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanSupPowOfForallCompleteDvrLocalTestStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanSupPowOfForallCompleteDvrLocalTest
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrdGeOfForall
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanSupPowOfForallCompleteDvrLocalTestStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_span_sup_pow_of_forall_complete_dvr_local_test : ∀ (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [IsIntegrallyClosed O] [CharZero O] [Algebra.EssFiniteType ℤ O] (g : O) (b : ℕ → O), g ≠ 0 → (∀ m n, m ≤ n → b m - b n ∈ maximalIdeal O ^ m) → (∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V], IsAdicComplete (maximalIdeal V) V → ∀ ρ : O →+* V, Function.Injective ρ → IsLocalHom ρ → ∀ e, ρ (b e) ∈ Ideal.span {ρ g} ⊔ maximalIdeal V ^ e) → ∀ n, b n ∈ Ideal.span {g} ⊔ maximalIdeal O ^ n := by sorry
