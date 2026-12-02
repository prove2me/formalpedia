-- Prove2me | Theorems.hex_80.hex_6e.Thm_GlobalTheory_SupTau_arith
-- name    : GlobalTheory.SupTau.arith
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:28:07.37862+00:00
-- url     : https://prove2.me/theorems/806ec435-f1a6-550d-8680-855e492aca07
-- title:
--   Sup Tau: arith
-- statement:
--   The Sup Tau construction uses the arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HsqNonneg.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HsqNonneg.lean#L18-L26

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSidesStatement
import Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentClosureStatement
import Definitions.hex_cd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HsqNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SupTau

theorem GlobalTheory.SupTau.arith (a a' d e A A' : ℝ) (n : ℕ) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hd : 0 < d) (he : 0 < e) (hA : 0 ≤ A)
    (hA' : 0 ≤ A') (h : a ^ 2 * d / e ≤ A ^ n) (h' : a' ^ 2 * d / e ≤ A' ^ n) :
    a' * a * d / e ≤ Real.sqrt (A * A') ^ n := by sorry
