-- Prove2me | Theorems.hex_66.hex_dd.Thm_Formalism_GM_DimensionMonotonicity_isWH_hom
-- name    : Formalism.GM.DimensionMonotonicity.isWH_hom
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:47:58.039271+00:00
-- url     : https://prove2.me/theorems/66dd29f6-42c1-464f-bd19-dcf3f1260dd6
-- title:
--   Dimension Monotonicity: is WH hom
-- statement:
--   The Dimension Monotonicity construction uses the is WH hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/WeightSpaceDimensionMonotone.lean#L1804-L1809
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/WeightSpaceDimensionMonotone.lean#L1804-L1809

import Definitions.hex_df.hex_dd.Def_Formalism_MahlerMeasure_StatementTM
import Definitions.hex_1f.hex_2f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeY
import Definitions.hex_96.hex_0e.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeBij
import Definitions.hex_41.hex_8c.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeInto
import Mathlib
import Definitions.hex_2a.hex_c1.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_WeightSpaceDimensionMonotone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.DimensionMonotonicity
open MvPolynomial Finset Formalism.GM.M

theorem Formalism.GM.DimensionMonotonicity.isWH_hom {σ R M M' : Type} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid M'] (E : M →+ M')
    (w : σ → M) {F : MvPolynomial σ R} {ν : M} (h : IsWeightedHomogeneous w F ν) :
    IsWeightedHomogeneous (E ∘ w) F (E ν) := by sorry
