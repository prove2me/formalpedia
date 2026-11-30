-- Prove2me | Theorems.hex_9b.hex_17.Thm_UpperTheory_V_U3_exists_univ
-- name    : UpperTheory.V.U3.exists_univ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:27:24.465545+00:00
-- url     : https://prove2.me/theorems/9b179972-a9da-5d6c-9ecd-c8d04088558f
-- title:
--   U3: exists univ
-- statement:
--   The U3 construction uses the exists univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/UnivEx.lean#L342-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/UnivEx.lean#L342-L412

import Definitions.hex_95.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Rigid0
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
import Definitions.hex_88.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_UnivEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV

theorem UpperTheory.V.U3.exists_univ :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] (l : ℕ) [Fact l.Prime] [CharP (ResidueField O) l]
      {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ]
      (η : Γ →* ℤˣ) (Ψ : Γ →* Oˣ), IsLocallyConstant η → IsLocallyConstant (barChar O Ψ) → ∀ N : Set Γ, (∀ g ∈ N, rbar O η Ψ g = 1) →
      ∀ (M : Subgroup Γ) [M.Normal], M = (Subgroup.normalClosure N).topologicalClosure →
      PhiCond (Γ ⧸ M) l → Nonempty (Univ (Kills (O := O) (η := η) (Ψ := Ψ) N)) := by sorry
