-- Prove2me | Theorems.hex_71.hex_bf.Thm_UpperTheory_isFixP_order_pow_iff_le_and_assoc_pow
-- name    : UpperTheory.isFixP_order_pow_iff_le_and_assoc_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:43:03.753052+00:00
-- url     : https://prove2.me/theorems/71bfe50e-fff3-5f6b-8f45-eedf41fe93e9
-- title:
--   Upper Theory: is Fix P order pow iff le and assoc pow
-- statement:
--   The Upper Theory construction uses the is Fix P order pow iff le and assoc pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsFixPOrderPowIffLeAndAssocPow.lean#L39-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsFixPOrderPowIffLeAndAssocPow.lean#L39-L209

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_03.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsFixPOrderPowIffLeAndAssocPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK

theorem UpperTheory.isFixP_order_pow_iff_le_and_assoc_pow :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ → τ ^ 2 - 4 ≠ 0 → ∀ (π : O) (n : ℕ) (e : Oˣ) (h : O) (x : Etau K τ), Cond π n e h x → ∀ (t : K) (m : ℕ), IsFixP O τ t (Ord O (yy π m x)) ↔ m ≤ n ∧ ∃ u : Oˣ, t * algebraMap O K (π ^ m) = algebraMap O K u * algebraMap O K (π ^ n) := by sorry
