-- Prove2me | Theorems.hex_b5.hex_1a.Thm_UpperTheory_V_Alg_chart_sum
-- name    : UpperTheory.V.Alg.chart_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:19.334145+00:00
-- url     : https://prove2.me/theorems/b51ad8b3-203f-5ba7-a0bd-72fb86a595df
-- title:
--   Alg: chart sum
-- statement:
--   The Alg construction uses the chart sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ChartSum.lean#L178-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ChartSum.lean#L178-L369

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_ae.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartSum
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

theorem UpperTheory.V.Alg.chart_sum :
    ∀ (O X : Type) [CommRing O] [IsDomain O] [AddCommGroup X] (T : Type) [Fintype T] (B : T → Type) [∀ v, CommRing (B v)] [∀ v, Algebra O (B v)] (WB : ∀ v, WPres O X (B v)) (hB : ∀ v, (WB v).HasOrigin)
      (τ : T → Type) [∀ v, Fintype (τ v)] (wt : ∀ v, τ v → X) (φ : ∀ v, B v →ₐ[O] MvPowerSeries (τ v) (FractionRing O)), (∀ v, IsChart (WB v).part ((WB v).origin (hB v)) (wt v) (φ v)) →
      ∀ (R : Type) [CommRing R] [Algebra O R] (W : WPres O X R) (e : (Σ v, (WB v).σ) ≃ W.σ), (∀ v s, W.wt (e ⟨v, s⟩) = (WB v).wt s) →
      RingHom.ker W.π = ⨆ v, (RingHom.ker (WB v).π).map (MvPowerSeries.rename fun s => e ⟨v, s⟩) →
      ∃ (h : W.HasOrigin) (ψ : R →ₐ[O] MvPowerSeries (Σ v, τ v) (FractionRing O)), IsChart W.part (W.origin h) (fun p => wt p.1 p.2) ψ ∧
        ∀ v s, ψ (W.z (e ⟨v, s⟩)) = MvPowerSeries.rename (Sigma.mk v) (φ v ((WB v).z s)) := by sorry
