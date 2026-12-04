-- Prove2me | Theorems.hex_be.hex_36.Thm_GlobalTheory_RealInd_Stages_stageFun_of_mem
-- name    : GlobalTheory.RealInd.Stages.stageFun_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:38:34.186536+00:00
-- url     : https://prove2.me/theorems/be36dee4-b398-524a-991d-d8dbcbc1c41b
-- title:
--   Stages: stage Fun of mem
-- statement:
--   The Stages construction uses the stage Fun of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrOfNotMem.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrOfNotMem.lean#L33-L35

import Mathlib
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL GlobalTheory.FlagMeas GlobalTheory.RealInd
open GlobalTheory GlobalTheory.RealInd GlobalTheory.RealInd.Stages
variable {n a b : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.RealInd.Stages.stageFun_of_mem {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {M : Subgroup (UJ ε)} {Fsp : Submodule ℂ (UJ ε → U)} (ι : Fsp →ₗ[ℂ] V) {F : UJ ε → U} {g : UJ ε}
    (h : restr M F g ∈ Fsp) : stageFun M Fsp ι F g = ι ⟨_, h⟩ := by sorry
