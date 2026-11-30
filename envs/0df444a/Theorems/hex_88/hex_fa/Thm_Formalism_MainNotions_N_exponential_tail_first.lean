-- Prove2me | Theorems.hex_88.hex_fa.Thm_Formalism_MainNotions_N_exponential_tail_first
-- name    : Formalism.MainNotions.N.exponential_tail_first
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:32:50.555814+00:00
-- url     : https://prove2.me/theorems/88fa8590-ae92-58c3-8548-60c62953538a
-- title:
--   N: exponential tail first
-- statement:
--   The N construction uses the exponential tail first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L182-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L182-L225

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology

theorem Formalism.MainNotions.N.exponential_tail_first (x ε f r k : ℝ) (g : ℕ) (hx1 : 1 ≤ x) (hε0 : 0 < ε) (hε1 : ε < 1 / 52)
    (hr0 : 0 ≤ r) (hk1 : 1 ≤ k) (hf : f ≤ 2 * x ^ 3) (hr : r ≤ 2 * x ^ 5)
    (g1 : (k * Real.exp (x ^ ε)) ^ 8 ≤ (g : ℝ)) (g3 : Real.log g ≤ x ^ (ε / 100) * x ^ ε) :
    f * r ^ 5 * Real.log g * (g : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 64 * x ^ 29 * Real.exp (-(4 * x ^ ε)) := by sorry
