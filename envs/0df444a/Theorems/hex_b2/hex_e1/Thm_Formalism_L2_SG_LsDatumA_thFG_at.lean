-- Prove2me | Theorems.hex_b2.hex_e1.Thm_Formalism_L2_SG_LsDatumA_thFG_at
-- name    : Formalism.L2.SG.LsDatumA.thFG_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:33:05.976313+00:00
-- url     : https://prove2.me/theorems/b2e133df-7afe-5ea2-9b7b-9db71c96795d
-- title:
--   Ls Datum A: th FG at
-- statement:
--   The Ls Datum A construction uses the th FG at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumAFG.lean#L125-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumAFG.lean#L125-L134

import Mathlib
import Definitions.hex_a3.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumATools
import Definitions.hex_69.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocOProj
import Definitions.hex_43.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAFG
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

theorem Formalism.L2.SG.LsDatumA.thFG_at (M : Model F E) (r : ℕ) (hM : M.OK) : ThFG M r := by sorry
