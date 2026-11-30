-- Prove2me | Theorems.hex_b6.hex_1a.Thm_GroundTheory_Global_eq_of_under_eq_of_le_stabilizer
-- name    : GroundTheory.Global.eq_of_under_eq_of_le_stabilizer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:52:32.073161+00:00
-- url     : https://prove2.me/theorems/b61ae62f-8f5e-5520-a1f3-23386be7946d
-- title:
--   Global: eq of under eq of le stabilizer
-- statement:
--   The Global construction uses the eq of under eq of le stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevFrobenius.lean#L66-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevFrobenius.lean#L66-L81

import Mathlib
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Definitions.hex_9a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]

theorem GroundTheory.Global.eq_of_under_eq_of_le_stabilizer (H : Subgroup Gal(L/K)) (w w' : HeightOneSpectrum (𝓞 L))
    (hH : H ≤ MulAction.stabilizer Gal(L/K) w.asIdeal)
    (h : w'.asIdeal.under (𝓞 (fixedField H)) = w.asIdeal.under (𝓞 (fixedField H))) : w' = w := by sorry
