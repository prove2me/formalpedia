-- Prove2me | Theorems.hex_91.hex_39.Thm_UpperTheory_exists_unit_smul_order_of_mem_gs
-- name    : UpperTheory.exists_unit_smul_order_of_mem_gs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:43:03.621137+00:00
-- url     : https://prove2.me/theorems/9139ffc5-9d91-5d2e-8db7-a191831dfae4
-- title:
--   Upper Theory: exists unit smul order of mem gs
-- statement:
--   The Upper Theory construction uses the exists unit smul order of mem gs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsUnitSmulOrderOfMemGs.lean#L6-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsUnitSmulOrderOfMemGs.lean#L6-L95

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_1b.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsUnitSmulOrderOfMemGs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK

theorem UpperTheory.exists_unit_smul_order_of_mem_gs :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ → τ ^ 2 - 4 ≠ 0 → ∀ (π : O) (n : ℕ) (e : Oˣ) (h : O) (x : Etau K τ), Cond π n e h x → ∀ (t : Kˣ) (S : Set (Etau K τ)), S ∈ PS.Gs O τ t 1 → ∃ (m : ℕ) (r : Kˣ) (u : (Etau K τ)ˣ), u ∈ Gu O τ ∧ S = PS.ml (PS.sc τ r * u) (Ord O (yy π m x)) := by sorry
