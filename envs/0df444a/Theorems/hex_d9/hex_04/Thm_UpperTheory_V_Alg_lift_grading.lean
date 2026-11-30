-- Prove2me | Theorems.hex_d9.hex_04.Thm_UpperTheory_V_Alg_lift_grading
-- name    : UpperTheory.V.Alg.lift_grading
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:11:31.410316+00:00
-- url     : https://prove2.me/theorems/d904b62f-0793-5851-9984-f64d6b0702c6
-- title:
--   Alg: lift grading
-- statement:
--   The Alg construction uses the lift grading property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/LiftGrading.lean#L6-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/LiftGrading.lean#L6-L40

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_3a.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoordGrading
import Definitions.hex_eb.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_LiftGrading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.lift_grading :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (Γ ι : Type) [Group Γ] [TopologicalSpace Γ] [Fintype ι] [DecidableEq ι] (rbar : Γ →* Matrix ι ι (ResidueField O)) (w : ι → X) (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (r : Lift O rbar R) (c : Γ → ι → ι → O),
      (∀ g a b, residue O (c g a b) = rbar g a b) → (∀ g a b, w a ≠ w b → c g a b = 0) → r.Generates → r.TStable w →
      ∃ W : WPres O X R, (∀ g a b, r.hom g a b ∈ W.part (w a - w b)) ∧
        ∀ i, ∃ g a b, W.z i = r.hom g a b - algebraMap O R (c g a b) ∧ W.wt i = w a - w b := by sorry
