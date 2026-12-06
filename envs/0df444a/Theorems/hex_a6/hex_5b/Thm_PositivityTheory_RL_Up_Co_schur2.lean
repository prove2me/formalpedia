-- Prove2me | Theorems.hex_a6.hex_5b.Thm_PositivityTheory_RL_Up_Co_schur2
-- name    : PositivityTheory.RL.Up.Co.schur2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T21:00:15.049945+00:00
-- url     : https://prove2.me/theorems/a65bb66a-97ef-5023-94c9-450cf4d799d8
-- title:
--   Co: schur2
-- statement:
--   The Co construction uses the schur2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieE.lean#L172-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieE.lean#L172-L274

import Mathlib
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Definitions.hex_76.hex_c2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieD
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open PositivityTheory.RL.Up.Co
variable {l : Type} [Fintype l] (c : Co F κ l)

theorem PositivityTheory.RL.Up.Co.schur2 {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (T : Module.End ℂ ((κ → AF F) → ℂ))
    (hadm : ∀ l ∈ (adeleClass F).adm κ, l ∘ₗ T ∈ (adeleClass F).adm κ) (ω : Sch l →L[ℂ] Sch l)
    (hfin : ∀ w : (κ → AF F) × (κ → AF F), pairA F 0 1 • w = w → ∀ Φ ∈ schA F κ, T (schr ψ w Φ) = schr ψ w (T Φ))
    (hinf : ∀ w, At (evI F) w → ∀ f, ∀ g ∈ SB (κ → Af F),
      T (pureA F (c.P (ω (rhoS (c.vec w) f))) g) = schr ψ w (T (pureA F (c.P (ω f)) g))) :
    ∃ z : ℂ, ∀ f, ∀ g ∈ SB (κ → Af F), T (pureA F (c.P (ω f)) g) = z • pureA F (c.P f) g := by sorry
