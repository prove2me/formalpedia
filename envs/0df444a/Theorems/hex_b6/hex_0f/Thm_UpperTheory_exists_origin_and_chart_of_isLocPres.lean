-- Prove2me | Theorems.hex_b6.hex_0f.Thm_UpperTheory_exists_origin_and_chart_of_isLocPres
-- name    : UpperTheory.exists_origin_and_chart_of_isLocPres
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:47:10.991266+00:00
-- url     : https://prove2.me/theorems/b60f6511-16c8-5e86-b954-5cda64959104
-- title:
--   Upper Theory: exists origin and chart of is Loc Pres
-- statement:
--   The Upper Theory construction uses the exists origin and chart of is Loc Pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsOriginAndChartOfIsLocPres.lean#L108-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsOriginAndChartOfIsLocPres.lean#L108-L163

import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Definitions.hex_34.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsOriginAndChartOfIsLocPres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.U3.Mop

theorem UpperTheory.exists_origin_and_chart_of_isLocPres :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {H : Type} [Group H] [TopologicalSpace H] {η : H →* ℤˣ} {Ψ : H →* Oˣ}
          (U : Univ (GCond.noCondition O η Ψ)) (I : Ideal U.R) (x : U.R →ₐ[O] O) {τ : Type} [Fintype τ] (w : τ → ℤ) (φ : U.R →ₐ[O] MvPowerSeries τ (FractionRing O))
          (WB : WPres O ℤ (U.R ⧸ I)), IsBase η Ψ U.r.hom x → LocChart U I x w φ → IsLocPres U I WB →
          ∃ hB : WB.HasOrigin, (WB.origin hB).comp (Ideal.Quotient.mkₐ O I) = x ∧
            ∃ φb : (U.R ⧸ I) →ₐ[O] MvPowerSeries τ (FractionRing O), IsChart WB.part (WB.origin hB) w φb := by sorry
