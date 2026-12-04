-- Prove2me | Theorems.hex_4d.hex_6f.Thm_Formalism_L2_SG_RootPatterns_rootCoords_cont
-- name    : Formalism.L2.SG.RootPatterns.rootCoords_cont
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:21:10.855094+00:00
-- url     : https://prove2.me/theorems/4d6f2059-2124-5a4f-a844-c8d65cb570ae
-- title:
--   Root Patterns: root Coords cont
-- statement:
--   The Root Patterns construction uses the root Coords cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RootPatterns.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RootPatterns.lean#L37-L47

import Definitions.hex_7b.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealConjugatorData
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RootPatterns
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.RealConjugatorData
variable {D : D7}

theorem Formalism.L2.SG.RootPatterns.rootCoords_cont (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (p : Point ℂ (r + 1)) :
    Continuous (rootCoords k r z p) := by sorry
