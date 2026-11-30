-- Prove2me | Theorems.hex_b7.hex_1e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_locToCompl_algebraMap
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.locToCompl_algebraMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:15:21.738437+00:00
-- url     : https://prove2.me/theorems/b71e297b-c6e1-5321-8edc-05c1f8e16312
-- title:
--   Etale Weight Gaps: loc To Compl algebra Map
-- statement:
--   The Etale Weight Gaps construction uses the loc To Compl algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsIrreducibleLocToCompl.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsIrreducibleLocToCompl.lean#L45-L47

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {R : Type} [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.locToCompl_algebraMap (a : R) :
    locToCompl K v (algebraMap R (Localization.AtPrime v.asIdeal) a) = algebraMap R (v.adicCompletionIntegers K) a := by sorry
