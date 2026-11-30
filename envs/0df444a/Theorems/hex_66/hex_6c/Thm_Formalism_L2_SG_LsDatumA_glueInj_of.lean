-- Prove2me | Theorems.hex_66.hex_6c.Thm_Formalism_L2_SG_LsDatumA_glueInj_of
-- name    : Formalism.L2.SG.LsDatumA.glueInj_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:33:14.258426+00:00
-- url     : https://prove2.me/theorems/666c3dbc-c0fc-58ea-9d94-100a6fcb669b
-- title:
--   Ls Datum A: glue Inj of
-- statement:
--   The Ls Datum A construction uses the glue Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumAInj.lean#L83-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumAInj.lean#L83-L158

import Mathlib
import Definitions.hex_97.hex_38.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlueBackOf
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Definitions.hex_ca.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAInj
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

theorem Formalism.L2.SG.LsDatumA.glueInj_of (M : Model F E) (r n : ℕ) (hM : M.OK) (hC : CorrIso M r n) : GlueInj M r n := by sorry
