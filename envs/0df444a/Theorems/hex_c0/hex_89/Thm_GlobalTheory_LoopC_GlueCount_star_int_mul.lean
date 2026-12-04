-- Prove2me | Theorems.hex_c0.hex_89.Thm_GlobalTheory_LoopC_GlueCount_star_int_mul
-- name    : GlobalTheory.LoopC.GlueCount.star_int_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:57:01.45599+00:00
-- url     : https://prove2.me/theorems/c0891435-03f1-5ab9-bcbe-b6bea1451d1b
-- title:
--   Glue Count: star int mul
-- statement:
--   The Glue Count construction uses the star int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardGluedMiddleLatticesEqPowPrimeSubOne.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardGluedMiddleLatticesEqPowPrimeSubOne.lean#L56-L60

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardGluedMiddleLatticesEqPowPrimeSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GlueCount
open Formalism.HermitianLatticesTheory GlobalTheory.Mass.RowPerp
variable {K V W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W]

theorem GlobalTheory.LoopC.GlueCount.star_int_mul (s : 𝓞 K) {x : K} (hx : x ∈ (1 : Submodule (𝓞 K) K)) :
    star (s : K) * x ∈ (1 : Submodule (𝓞 K) K) := by sorry
