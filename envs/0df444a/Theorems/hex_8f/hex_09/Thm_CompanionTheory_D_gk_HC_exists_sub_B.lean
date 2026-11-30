-- Prove2me | Theorems.hex_8f.hex_09.Thm_CompanionTheory_D_gk_HC_exists_sub_B
-- name    : CompanionTheory.D.gk.HC.exists_sub_B
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:30:04.841554+00:00
-- url     : https://prove2.me/theorems/8f0983e7-d5c8-5a92-878d-013697b8ce09
-- title:
--   HC: exists sub B
-- statement:
--   The HC construction uses the exists sub B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/GrowthOfBasic.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/GrowthOfBasic.lean#L25-L42

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_69.hex_5a.Def_CompanionTheory_AutomorphicTheory_HarishChandraMultiplicity_HCMult
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Definitions.hex_28.hex_d2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_GrowthOfBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem CompanionTheory.D.gk.HC.exists_sub_B (hK : KFSm) (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ)
    (hirr : Formalism.MainNotions.S.IsIrredOn (Formalism.MainNotions.S.UJset ε) σ) {v : smD ε σ} (hv : v ∈ KF ε σ) :
    ∃ S : Submodule ℂ (smD ε σ), FiniteDimensional ℂ S ∧ v ∈ S ∧ (S : Set (smD ε σ)) ⊆ KF ε σ ∧
      IsKStableSub ε (smE ε σ) S ∧ ∀ k ∈ Kset ε, ∀ w ∈ S, ∃ w' ∈ S, (w' : H) = σ k w := by sorry
