-- Prove2me | Theorems.hex_c2.hex_8c.Thm_GlobalTheory_RadCov_FullFlag_rkK_mono
-- name    : GlobalTheory.RadCov.FullFlag.rkK_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:33.810712+00:00
-- url     : https://prove2.me/theorems/c28c26dd-3459-53be-bf7d-338b9b61a67d
-- title:
--   Full Flag: rk K mono
-- statement:
--   The Full Flag construction uses the rk K mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSelfDualFlagOfSaturatedIsotropicFlag.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSelfDualFlagOfSaturatedIsotropicFlag.lean#L9-L11

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_ee.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSelfDualFlagOfSaturatedIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.RadCov GlobalTheory.RadCov.FullFlag

theorem GlobalTheory.RadCov.FullFlag.rkK_mono {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [FiniteDimensional K V] {M N : Submodule (𝓞 K) V} (h : M ≤ N) : Formalism.HN.rkK M ≤ Formalism.HN.rkK N := by sorry
