-- Prove2me | Theorems.hex_5c.hex_46.Thm_UpperTheory_exists_locallyConstant_twistedCocycle_ne_zero_of_frameOk
-- name    : UpperTheory.exists_locallyConstant_twistedCocycle_ne_zero_of_frameOk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:19:26.164303+00:00
-- url     : https://prove2.me/theorems/5c460d4e-41a6-5abb-9e02-6b1c90851587
-- title:
--   Upper Theory: exists locally Constant twisted Cocycle ne zero of frame Ok
-- statement:
--   The Upper Theory construction uses the exists locally Constant twisted Cocycle ne zero of frame Ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ExistsLocallyConstantTwistedCocycleNeZeroOfFrameOk.lean#L12-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ExistsLocallyConstantTwistedCocycleNeZeroOfFrameOk.lean#L12-L55

import Definitions.hex_7e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrSMul
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_47.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SmoothVectorFixedByOpenSubgroup
import Definitions.hex_52.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfKernel
import Definitions.hex_e7.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ExistsLocallyConstantTwistedCocycleNeZeroOfFrameOk
import Theorems.hex_d1.hex_0e.Thm_UpperTheory_V_Fr_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.exists_locallyConstant_twistedCocycle_ne_zero_of_frameOk :
    ∀ {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] {F : Frame l k} {C₀ : ℕ}, F.Ok C₀ → ∃ u : F.G0 → k, IsLocallyConstant u ∧ (∀ g h : F.G0, u (g * h) = (F.Ψ h : k) * u g + u h) ∧ (∀ g : F.G0, u (F.star g) = (((F.Ψ g)⁻¹ : kˣ) : k) * u g) ∧ (∀ v, ∃ α : k, ∀ s, u (F.loc0 v s) = ((F.Ψ (F.loc v s) : k) - 1) * α) ∧ u ≠ 0 := by sorry
