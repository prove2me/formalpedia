-- Prove2me | Theorems.hex_c8.hex_e5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_irreducible_algebraMap_int
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.irreducible_algebraMap_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:58:32.205859+00:00
-- url     : https://prove2.me/theorems/c8e57868-5bc8-5e53-846b-5f18d5d26c4a
-- title:
--   Etale Weight Gaps: irreducible algebra Map int
-- statement:
--   The Etale Weight Gaps construction uses the irreducible algebra Map int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsIrreducibleLocToCompl.lean#L54-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsIrreducibleLocToCompl.lean#L54-L93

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.irreducible_algebraMap_int {π : R} (h : v.intValuation π = WithZero.exp (-1)) :
    Irreducible (algebraMap R (v.adicCompletionIntegers K) π) := by sorry
