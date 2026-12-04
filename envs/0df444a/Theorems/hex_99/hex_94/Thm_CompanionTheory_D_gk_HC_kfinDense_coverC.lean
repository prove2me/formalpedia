-- Prove2me | Theorems.hex_99.hex_94.Thm_CompanionTheory_D_gk_HC_kfinDense_coverC
-- name    : CompanionTheory.D.gk.HC.kfinDense_coverC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:15.897462+00:00
-- url     : https://prove2.me/theorems/99940878-20f2-542e-9ed2-82b11f8e3675
-- title:
--   HC: kfin Dense cover C
-- statement:
--   The HC construction uses the kfin Dense cover C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/BoundedOperators.lean#L43-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/BoundedOperators.lean#L43-L108

import Definitions.hex_d0.hex_c5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_AdmissibleVectors
import Definitions.hex_24.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_BoundedOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq KFin)
variable {p q : ℕ} {T : GrpData p q}

theorem CompanionTheory.D.gk.HC.kfinDense_coverC
    (hD : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ →
      Dense {v : H | Formalism.MainNotions.S.IsKFin ε σ v})
    (πU : URep T) : Dense {x | KFin T πU.π x} := by sorry
