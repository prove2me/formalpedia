-- Prove2me | Theorems.hex_64.hex_bb.Thm_P2M_GlobalTheory_SplitTorus_mem_flagM__2327f5787457
-- name    : P2M_GlobalTheory_SplitTorus_mem_flagM__2327f5787457
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:55:29.659157+00:00
-- url     : https://prove2.me/theorems/64bb7696-4432-55f0-8f13-99633c26be10
-- title:
--   P2 M Global Theory Split Torus mem flag M  2327f5787457: P2 M Global Theory Split Torus mem flag M  2327f5787457
-- statement:
--   The P2 M Global Theory Split Torus mem flag M  2327f5787457 construction uses the P2 M Global Theory Split Torus mem flag M  2327f5787457 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean#L195-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean#L195-L210

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_SplitTorus_mem_flagM__2327f5787457 {a : ℕ} {j : Fin a → ℕ} {W : Flag n a} (hW : IsIsoFlag ε j W) (h : 0 < a)
    {e : Fin n → ℂ} (he : e ∈ W ⟨1, Nat.succ_lt_succ h⟩) (g : Formalism.REAL.UJ ε)
    (hk : ∀ y, bJ ε e y = 0 → (∃ s : ℂ, uMat g *ᵥ y = y + s • e) ∧ ∃ s : ℂ, (uMat g)ᴴ *ᵥ y = y + s • e) :
    g ∈ flagM ε W := by sorry

alias «GlobalTheory».«SplitTorus».«mem_flagM'» := P2M_GlobalTheory_SplitTorus_mem_flagM__2327f5787457
