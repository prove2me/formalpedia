-- Prove2me | Theorems.hex_55.hex_19.Thm_UpperTheory_relIndex_stabilizer_level_one_of_isSquare_unit
-- name    : UpperTheory.relIndex_stabilizer_level_one_of_isSquare_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:43:13.269715+00:00
-- url     : https://prove2.me/theorems/551969db-9b3b-53e0-baf0-23c53d89d261
-- title:
--   Upper Theory: rel Index stabilizer level one of is Square unit
-- statement:
--   The Upper Theory construction uses the rel Index stabilizer level one of is Square unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RelIndexStabilizerLevelOneOfIsSquareUnit.lean#L265-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RelIndexStabilizerLevelOneOfIsSquareUnit.lean#L265-L334

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_7a.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SqrtO
import Definitions.hex_d9.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RelIndexStabilizerLevelOneOfIsSquareUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK

theorem UpperTheory.relIndex_stabilizer_level_one_of_isSquare_unit :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ → τ ^ 2 - 4 ≠ 0 → ∀ (π : O) (n : ℕ) (e : Oˣ) (h : O) (x : Etau K τ), Cond π n e h x → (¬ IsSquare (e : O) → (Hu O (yy π 1 x)).relIndex (Gu O τ) = Nat.card (IsLocalRing.ResidueField O) + 1) ∧ (IsSquare (e : O) → (Hu O (yy π 1 x)).relIndex (Gu O τ) + 1 = Nat.card (IsLocalRing.ResidueField O)) := by sorry
