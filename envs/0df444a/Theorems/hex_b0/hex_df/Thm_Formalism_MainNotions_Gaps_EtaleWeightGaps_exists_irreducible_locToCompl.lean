-- Prove2me | Theorems.hex_b0.hex_df.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_irreducible_locToCompl
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_irreducible_locToCompl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:17:10.84201+00:00
-- url     : https://prove2.me/theorems/b0df8172-e019-43ac-9d37-983620b91a3f
-- title:
--   Etale Weight Gaps: exists irreducible loc To Compl
-- statement:
--   The Etale Weight Gaps construction uses the exists irreducible loc To Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsIrreducibleLocToCompl.lean#L95-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsIrreducibleLocToCompl.lean#L95-L122

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_irreducible_locToCompl :
    ∃ ϖ : Localization.AtPrime v.asIdeal, Irreducible ϖ ∧ Irreducible (locToCompl K v ϖ) := by sorry
