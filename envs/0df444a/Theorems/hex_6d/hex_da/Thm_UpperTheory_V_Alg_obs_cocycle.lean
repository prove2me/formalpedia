-- Prove2me | Theorems.hex_6d.hex_da.Thm_UpperTheory_V_Alg_obs_cocycle
-- name    : UpperTheory.V.Alg.obs_cocycle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:26:00.649673+00:00
-- url     : https://prove2.me/theorems/6dda6891-adea-5b49-b7d2-45aa30a8261f
-- title:
--   Alg: obs cocycle
-- statement:
--   The Alg construction uses the obs cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ObsCocycle.lean#L141-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ObsCocycle.lean#L141-L277

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
import Definitions.hex_f8.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhSmall
import Definitions.hex_8a.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ObsCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.obs_cocycle :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (ι X : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup X] (w : ι → X) (Φ : FormData O w), IsUnit (2 : O) → ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (rbar : Γ →* Matrix ι ι (ResidueField O)) (r0 : Lift O rbar O) (hbar : Φ.Normalises rbar), Φ.Normalises r0.hom → ∀ (F : Frame Γ) (A : Type) [CommRing A] [Algebra O A] [IsCO O A] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (p : A →ₐ[O] R), Function.Surjective p → maximalIdeal A * RingHom.ker p = ⊥ → ∀ (W : WPres O X A) (j : X) (co : A → ResidueField O),
          (∀ x ∈ RingHom.ker p, ∀ y ∈ RingHom.ker p, co (x + y) = co x + co y) → (∀ (a : A), ∀ x ∈ RingHom.ker p, co (a * x) = res O A a * co x) → (∀ j', j' ≠ j → ∀ x ∈ RingHom.ker p, x ∈ W.part j' → co x = 0) →
          ∀ (rt : Γ → Matrix ι ι A), (∀ s, Φ.HH (rt s * (r0.hom s⁻¹).map (algebraMap O A))) → (∀ a b, AdicCont (maximalIdeal A) fun s => rt s a b) → (∀ s a b, rt s a b ∈ W.part (w a - w b)) → (∀ s t, (rt s * rt t).map p = (rt (s * t)).map p) →
          ∀ (α : F.T → Matrix ι ι A) (ρ : ∀ v, Lift O (rbar.comp (F.φ v)) A), (∀ v, Φ.HH (α v)) → (∀ v a b, α v a b ∈ W.part (w a - w b)) → (∀ v, Φ.InH (r0.hom.comp (F.φ v)) A (ρ v)) → (∀ v s a b, (ρ v).hom s a b ∈ W.part (w a - w b)) → (∀ v s, (rt (F.φ v s) * α v).map p = (α v * (ρ v).hom s).map p) →
          ∀ (rq : ∀ q, Lift O (rbar.comp (F.ψ q)) A), (∀ q, Φ.InH (r0.hom.comp (F.ψ q)) A (rq q)) → (∀ q s a b, (rq q).hom s a b ∈ W.part (w a - w b)) → (∀ q s, (rt (F.ψ q s)).map p = ((rq q).hom s).map p) →
          ∃ z ∈ F.framedTwoCocycles (FormData.adRep hbar j), (∀ s t, (z.1 (s, t)).1 * rbar (s * t) = (rt s * rt t - rt (s * t)).map co) ∧ (∀ v s, (z.2.1 v s).1 * rbar (F.φ v s) = (rt (F.φ v s) * α v - α v * (ρ v).hom s).map co) ∧ ∀ q s, (z.2.2 q s).1 * rbar (F.ψ q s) = (rt (F.ψ q s) - (rq q).hom s).map co := by sorry
