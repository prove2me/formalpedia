-- Prove2me | Theorems.hex_9c.hex_83.Thm_GlobalTheory_SupTau_hsq_nonneg
-- name    : GlobalTheory.SupTau.hsq_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:28:09.842215+00:00
-- url     : https://prove2.me/theorems/9c83e87d-d5ad-5e94-b12d-718f69fdec00
-- title:
--   Sup Tau: hsq nonneg
-- statement:
--   The Sup Tau construction uses the hsq nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HsqNonneg.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HsqNonneg.lean#L12-L16

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSidesStatement
import Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentClosureStatement
import Definitions.hex_cd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HsqNonneg
import Theorems.hex_1c.hex_cd.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Hsq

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

theorem GlobalTheory.SupTau.hsq_nonneg (r : ℕ) (T b : ℝ) : 0 ≤ Hsq r T b := by sorry
