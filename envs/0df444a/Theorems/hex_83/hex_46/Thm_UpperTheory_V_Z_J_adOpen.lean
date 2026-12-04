-- Prove2me | Theorems.hex_83.hex_46.Thm_UpperTheory_V_Z_J_adOpen
-- name    : UpperTheory.V.Z.J.adOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:52.205383+00:00
-- url     : https://prove2.me/theorems/83466c4e-1f76-51d6-8bbd-cf96afe44d10
-- title:
--   J: ad Open
-- statement:
--   The J construction uses the ad Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/AdOpen.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/AdOpen.lean#L36-L50

import Definitions.hex_83.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
import Definitions.hex_af.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_OkFin
import Definitions.hex_9e.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_AdOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
open UpperTheory.V.Z.J.AdjointKernelOpen

theorem UpperTheory.V.Z.J.adOpen :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (F : Frame l (ResidueField O)) (C₀ : ℕ), F.Ok C₀ → (l : O) ≠ 0 → ∀ (B : Box F 3 O) (k : ℕ), B.Cont (maximalIdeal O) → IsOpen ((adK B k).ker : Set F.Γ) := by sorry
