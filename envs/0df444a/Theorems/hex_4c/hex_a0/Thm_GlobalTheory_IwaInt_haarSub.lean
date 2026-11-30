-- Prove2me | Theorems.hex_4c.hex_a0.Thm_GlobalTheory_IwaInt_haarSub
-- name    : GlobalTheory.IwaInt.haarSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:51:52.030832+00:00
-- url     : https://prove2.me/theorems/4ca0549c-791b-48d5-80d8-28c14647671d
-- title:
--   Iwa Int: haar Sub
-- statement:
--   The Iwa Int construction uses the haar Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L345-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L345-L388

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL
variable {n : ℕ}

theorem GlobalTheory.IwaInt.haarSub (p : Fin n × Fin n × Bool → Prop) [DecidablePred p] (Γ : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ)
    [MeasurableSpace Γ] [BorelSpace Γ]
    (hΓ : ∀ g : Γ, emb p (crd p g.1.1) = g.1.1)
    (hmul : ∀ x y, emb p (crd p x) = x → emb p (crd p y) = y → emb p (crd p (x * y)) = x * y)
    (hopen : IsOpen {v | ∃ g : Γ, g.1.1 = emb p v}) :
    ∃ μ : Measure Γ, SigmaFinite μ ∧ μ ≠ 0 ∧ μ.IsMulLeftInvariant ∧
      ∀ b : Γ, μ = ENNReal.ofReal |LinearMap.det (Rc p b.1.1) / LinearMap.det (Lc p b.1.1)| •
        Measure.map (fun x => x * b) μ := by sorry
