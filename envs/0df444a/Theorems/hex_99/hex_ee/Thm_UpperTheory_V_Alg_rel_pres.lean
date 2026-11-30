-- Prove2me | Theorems.hex_99.hex_ee.Thm_UpperTheory_V_Alg_rel_pres
-- name    : UpperTheory.V.Alg.rel_pres
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:11:37.836356+00:00
-- url     : https://prove2.me/theorems/99eec5d5-b889-5a07-861d-6207c69478d5
-- title:
--   Alg: rel pres
-- statement:
--   The Alg construction uses the rel pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/RelPres.lean#L87-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/RelPres.lean#L87-L143

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_2f.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PresNew
import Definitions.hex_44.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PresIndep
import Definitions.hex_3f.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerGen
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_b2.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PiSpanVariable
import Definitions.hex_65.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_RelPres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.rel_pres :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (B : Type) [CommRing B] [Algebra O B] [IsCO O B] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (WB : WPres O X B) (W₀ : WPres O X R) (i : B →ₐ[O] R), (∀ s, WB.z s ∈ maximalIdeal B) → (∀ s, W₀.z s ∈ maximalIdeal R) → (∀ s, i (WB.z s) ∈ W₀.part (WB.wt s)) →
      ∀ (τ : Type) [Fintype τ] (z : τ → R) (wt : τ → X), (∀ t, z t ∈ maximalIdeal R ∧ z t ∈ W₀.part (wt t)) →
      maximalIdeal R ≤ Ideal.span (Set.range z) ⊔ (maximalIdeal B).map i ⊔ maximalIdeal R ^ 2 →
      ∃ (W : WPres O X R) (κ : Type) (_ : Fintype κ) (e : WB.σ ⊕ τ ≃ W.σ) (f : κ → MvPowerSeries W.σ O) (wf : κ → X), IsRelPres WB i W e f wf ∧
        (∀ t, W.z (e (.inr t)) = z t ∧ W.wt (e (.inr t)) = wt t) ∧ (∀ j, W.part j = W₀.part j) ∧
        ∀ c : κ → O, ∑ u, c u • f u ∈ (RingHom.ker WB.π).map (MvPowerSeries.rename fun s => e (.inl s)) ⊔ maximalIdeal (MvPowerSeries W.σ O) * RingHom.ker W.π → ∀ u, c u ∈ maximalIdeal O := by sorry
