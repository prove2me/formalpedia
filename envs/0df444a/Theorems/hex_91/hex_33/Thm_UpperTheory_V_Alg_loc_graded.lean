-- Prove2me | Theorems.hex_91.hex_33.Thm_UpperTheory_V_Alg_loc_graded
-- name    : UpperTheory.V.Alg.loc_graded
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:19.907525+00:00
-- url     : https://prove2.me/theorems/9133108c-2e5c-57b3-b8fd-8e7a3c66ad4f
-- title:
--   Alg: loc graded
-- statement:
--   The Alg construction uses the loc graded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/LocGraded.lean#L327-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/LocGraded.lean#L327-L468

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_31.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSqz
import Definitions.hex_95.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ContSection
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
import Definitions.hex_3f.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerGen
import Definitions.hex_58.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_TactVanish
import Definitions.hex_ab.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_TchPoly
import Definitions.hex_e8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_LocGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
set_option maxHeartbeats 800000

theorem UpperTheory.V.Alg.loc_graded :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (ι X : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (w : ι → X) (Φ : FormData O w), IsUnit (2 : O) → ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (rbar : Γ →* Matrix ι ι (ResidueField O)) (r0 : Lift O rbar O) (hbar : Φ.Normalises rbar), Φ.Normalises r0.hom → ∀ (N : Subgroup Γ) (L : Cond O rbar), Φ.IsLocCond r0.hom N L →
      ∀ (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (p : R →ₐ[O] R'), Function.Surjective p → maximalIdeal R * RingHom.ker p = ⊥ → ∀ (W : WPres O X R), (∀ s, W.z s ∈ maximalIdeal R) → IsHomog O W.wt (RingHom.ker (p.comp W.π)) →
      ∀ r' : Lift O rbar R', Φ.InH r0.hom R' r' → L R' r' → (∀ s a b, r'.hom s a b ∈ (W.part (w a - w b)).map p.toLinearMap) →
      ∃ r : Lift O rbar R, Φ.InH r0.hom R r ∧ L R r ∧ r.map p = r' ∧ ∀ s a b, r.hom s a b ∈ W.part (w a - w b) := by sorry
