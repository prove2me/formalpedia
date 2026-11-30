-- Prove2me | Theorems.hex_aa.hex_82.Thm_GlobalTheory_NewPrime_CharDual_exists_char_ne_zero
-- name    : GlobalTheory.NewPrime.CharDual.exists_char_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:57:54.262478+00:00
-- url     : https://prove2.me/theorems/aa824d78-caf1-5f38-bba3-8a58348cb73e
-- title:
--   Char Dual: exists char ne zero
-- statement:
--   The Char Dual construction uses the exists char ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PerfectPairingFiniteModuleRowsCriterion.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PerfectPairingFiniteModuleRowsCriterion.lean#L12-L17

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_9f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerfectPairingFiniteModuleRowsCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun
  GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.CharDual

theorem GlobalTheory.NewPrime.CharDual.exists_char_ne_zero (n : ℕ) (hn : n ≠ 0) {G : Type} [AddCommGroup G]
    (hG : ∀ g : G, n • g = 0) {g : G} (hg : g ≠ 0) : ∃ φ : G →+ ZMod n, φ g ≠ 0 := by sorry
