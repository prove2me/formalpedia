-- Prove2me | Theorems.hex_7e.hex_a2.Thm_GlobalTheory_CycLevel_toZModPow_eq_of_norm_sub_le
-- name    : GlobalTheory.CycLevel.toZModPow_eq_of_norm_sub_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:37:48.79311+00:00
-- url     : https://prove2.me/theorems/7ea2debe-c78a-5e18-a955-52c9eb7b9cea
-- title:
--   Cyc Level: to ZMod Pow eq of norm sub le
-- statement:
--   The Cyc Level construction uses the to ZMod Pow eq of norm sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodCyclotomicCharReducesModPrimePow.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodCyclotomicCharReducesModPrimePow.lean#L12-L19

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterCongrRootOfUnityPow
import Definitions.hex_9a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodCyclotomicCharReducesModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.CycLevel

theorem GlobalTheory.CycLevel.toZModPow_eq_of_norm_sub_le {l : ℕ} [Fact l.Prime] (u : ℤ_[l]) (a : ℕ) (r : ℕ)
    (h : ‖(u : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(r : ℤ))) :
    (PadicInt.toZModPow r u : ZMod (l ^ r)) = (a : ZMod (l ^ r)) := by sorry
