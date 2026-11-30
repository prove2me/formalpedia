-- Prove2me | Theorems.hex_bd.hex_65.Thm_Formalism_L2_SG_LsDatumA_localCount_of_glue
-- name    : Formalism.L2.SG.LsDatumA.localCount_of_glue
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:32:36.038883+00:00
-- url     : https://prove2.me/theorems/bd656ddd-06ea-541d-ae44-02f102550ca0
-- title:
--   Ls Datum A: local Count of glue
-- statement:
--   The Ls Datum A construction uses the local Count of glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocalCountOfGlue.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocalCountOfGlue.lean#L21-L32

import Mathlib
import Definitions.hex_43.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAFG
import Definitions.hex_e8.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalCountOfGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem Formalism.L2.SG.LsDatumA.localCount_of_glue (M : Model F E) (r n : ℕ) (hM : M.OK) (hE : GlueEta M r) (hV : GlueConv M r)
    (hP : GenOfPrim M r n) (hR : ClaimR M r n) (h0 : ModSide0 M r n M.split.isSome)
    (hU : ModSideU M r n M.split.isSome) : Formalism.MainNotions.ThinScalesBound.FamilyLocalModel M r n := by sorry
