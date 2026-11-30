-- Prove2me | Theorems.hex_5c.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_mem_maximal_ideal_completion_iff
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.mem_maximal_ideal_completion_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:55:42.727743+00:00
-- url     : https://prove2.me/theorems/5cf3cc71-adbb-5083-a16d-0cc2e7dbc68e
-- title:
--   S0: mem maximal ideal completion iff
-- statement:
--   The S0 construction uses the mem maximal ideal completion iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PSplitT.lean#L111-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PSplitT.lean#L111-L156

import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial Filter Topology
open Formalism.UG Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.mem_maximal_ideal_completion_iff (r : R) :
    algebraMap R (v.adicCompletionIntegers K) r ∈ maximalIdeal (v.adicCompletionIntegers K) ↔ r ∈ v.asIdeal := by sorry
