-- Prove2me | Theorems.hex_61.hex_c2.Thm_GlobalTheory_T_exists_volumeOne_measure_definite_openCompact
-- name    : GlobalTheory.T.exists_volumeOne_measure_definite_openCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:07.500632+00:00
-- url     : https://prove2.me/theorems/61c2cdd3-02b8-5dc2-a9fc-bed6c8be85e1
-- title:
--   T: exists volume One measure definite open Compact
-- statement:
--   The T construction uses the exists volume One measure definite open Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVolumeOneMeasureDefiniteOpenCompactStatement.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVolumeOneMeasureDefiniteOpenCompactStatement.lean#L19-L21

import Mathlib
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVolumeOneMeasureDefiniteOpenCompact
import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_c6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVolumeOneMeasureDefiniteOpenCompactStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_volumeOne_measure_definite_openCompact : ∀ {D : D7} (V : HSp D) (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))), IsDefiniteSpace V → IsOpenCompactLevel V K →
  ∃ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), Links.IsMeasDef V K μ 𝓕 := by sorry
