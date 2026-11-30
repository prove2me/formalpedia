-- Prove2me | Theorems.hex_7f.hex_1f.Thm_UpperTheory_finite_lift_dualNumber_of_phiCond
-- name    : UpperTheory.finite_lift_dualNumber_of_phiCond
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:56.399872+00:00
-- url     : https://prove2.me/theorems/7f1fba79-85bd-47e4-ae67-0f48a7d9dc76
-- title:
--   Upper Theory: finite lift dual Number of phi Cond
-- statement:
--   The Upper Theory construction uses the finite lift dual Number of phi Cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/FiniteLiftDualNumberOfPhiCond.lean#L91-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/FiniteLiftDualNumberOfPhiCond.lean#L91-L133

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_89.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoFinite
import Definitions.hex_cb.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FiniteLiftDualNumberOfPhiCond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.finite_lift_dualNumber_of_phiCond :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] [CharP (ResidueField O) l] (Γ ι : Type) [Group Γ] [TopologicalSpace Γ] [Fintype ι] [DecidableEq ι] (rbar : Γ →* Matrix ι ι (ResidueField O)) [IsTopologicalGroup Γ] [CompactSpace Γ] [IsCO O (DualNumber (ResidueField O))], PhiCond Γ l → IsLocallyConstant rbar → Finite (Lift O rbar (DualNumber (ResidueField O))) := by sorry
