-- Prove2me | Theorems.hex_9e.hex_21.Thm_Formalism_MainNotions_Gaps_T0_length_comap_eq
-- name    : Formalism.MainNotions.Gaps.T0.length_comap_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:46.238156+00:00
-- url     : https://prove2.me/theorems/9e21f40f-b18e-5d7e-8012-718de55aa943
-- title:
--   T0: length comap eq
-- statement:
--   The T0 construction uses the length comap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/QlenEqZeroOfLe.lean#L39-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/QlenEqZeroOfLe.lean#L39-L63

import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SUnitsEulerDifference
import Definitions.hex_53.hex_d9.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepClosed
import Definitions.hex_7d.hex_54.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepDescent
import Definitions.hex_52.hex_d8.Def_Formalism_LogFactorialIndices_LogProductFormula
import Definitions.hex_a9.hex_ae.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QlenEqZeroOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0

theorem Formalism.MainNotions.Gaps.T0.length_comap_eq {O V W : Type} [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup W]
    [Module O W] (f : W →ₗ[O] V) (hf : Function.Injective f) (A B : Submodule O V)
    (hA : A ≤ LinearMap.range f) :
    Module.length O (↥(A.comap f) ⧸ (B.comap f).comap (A.comap f).subtype) =
      Module.length O (↥A ⧸ B.comap A.subtype) := by sorry
