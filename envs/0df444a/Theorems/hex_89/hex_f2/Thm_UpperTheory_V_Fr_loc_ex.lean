-- Prove2me | Theorems.hex_89.hex_f2.Thm_UpperTheory_V_Fr_loc_ex
-- name    : UpperTheory.V.Fr.loc_ex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:28:04.493079+00:00
-- url     : https://prove2.me/theorems/89f239c4-d3aa-5b5f-9cf9-077062c4c7f1
-- title:
--   Fr: loc ex
-- statement:
--   The Fr construction uses the loc ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ResEqOf.lean#L132-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ResEqOf.lean#L132-L178

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_0f.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_IsInternalCongr
import Definitions.hex_9b.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CoB
import Definitions.hex_25.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ClFin
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CplIs
import Definitions.hex_cd.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CplUniq
import Definitions.hex_6a.hex_90.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_AdditiveValuation_UnramExtY
import Definitions.hex_d2.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ResEqOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.loc_ex :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}, F.Ok C₀ → (n = 2 ∨ n = 3) → ∀ S : Space O F n, ∀ x : Ideal S.A, x.IsMaximal → S.mB ≤ S.π x → Nonempty (S.Loc x) := by sorry
