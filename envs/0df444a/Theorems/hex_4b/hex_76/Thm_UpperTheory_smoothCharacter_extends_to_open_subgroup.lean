-- Prove2me | Theorems.hex_4b.hex_76.Thm_UpperTheory_smoothCharacter_extends_to_open_subgroup
-- name    : UpperTheory.smoothCharacter_extends_to_open_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:27:33.073513+00:00
-- url     : https://prove2.me/theorems/4b761692-d082-5f2f-b546-69f1af6c8162
-- title:
--   Upper Theory: smooth Character extends to open subgroup
-- statement:
--   The Upper Theory construction uses the smooth Character extends to open subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/SmoothCharacterExtendsToOpenSubgroup.lean#L7-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/SmoothCharacterExtendsToOpenSubgroup.lean#L7-L52

import Definitions.hex_7e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrSMul
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_e5.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MemPowSmulLe
import Definitions.hex_fd.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SmoothCharacterExtendsToOpenSubgroup
import Theorems.hex_d4.hex_b3.Thm_UpperTheory_V_Fr_Frame_Low_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.smoothCharacter_extends_to_open_subgroup :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}, F.Ok C₀ → (n = 2 ∨ n = 3) → ∀ (S : Space O F n) (Q : Type) [CommRing Q] [Algebra (ResidueField O) Q] (ξ : S.A →+* Q), S.FPt ξ → (S.u.map ξ).IsBar (algebraMap (ResidueField O) Q) ∧ (∀ i j, IsLocallyConstant fun g => (S.u.map ξ).r g i j) ∧ ∀ ξ' : S.A →+* Q, S.FPt ξ' → (∀ g i j, ξ' (S.u.r g i j) = ξ (S.u.r g i j)) → ξ' = ξ := by sorry
