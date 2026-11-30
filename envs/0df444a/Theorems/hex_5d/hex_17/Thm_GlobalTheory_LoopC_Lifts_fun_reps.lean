-- Prove2me | Theorems.hex_5d.hex_17.Thm_GlobalTheory_LoopC_Lifts_fun_reps
-- name    : GlobalTheory.LoopC.Lifts.fun_reps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:37:26.097183+00:00
-- url     : https://prove2.me/theorems/5d177e23-ebcd-502a-9904-2a668c5ac31d
-- title:
--   Lifts: fun reps
-- statement:
--   The Lifts construction uses the fun reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSublatticeLiftsModuloFixingUnipotent.lean#L234-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSublatticeLiftsModuloFixingUnipotent.lean#L234-L274

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_12.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearFormsBoundedRepresentativesStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_53.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSublatticeLiftsModuloFixingUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Lifts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}

theorem GlobalTheory.LoopC.Lifts.fun_reps {u u' : D.what₂.Word} {F0 : Fb D u} {Λ : LatV D} (hSt : Stand D u u') (hB : IsBase D u F0)
    (hR : IsRowLat D F0 Λ) (hS' : IsSplit D F0 Λ) {P : LatW D} {s : ℕ} {Q : ℝ}
    (hP : SubOK D (L0X D Λ (lf D F0)) P s Q) :
    ∃ S : Finset (P →ₗ[𝓞 D.host.E] 𝓞 D.host.E), (S.card : ℝ) ≤ NT D u ^ 2 * Q ∧
      ∀ ψ : P →ₗ[𝓞 D.host.E] 𝓞 D.host.E, ∃ ψ₀ ∈ S, ∃ v ∈ L0X D Λ (lf D F0),
        ∀ p : P, (((ψ - ψ₀) p : 𝓞 D.host.E) : D.host.E) = (D.sp.X 0).hT v p := by sorry
