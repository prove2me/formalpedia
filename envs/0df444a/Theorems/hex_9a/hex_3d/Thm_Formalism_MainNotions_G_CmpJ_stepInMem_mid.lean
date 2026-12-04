-- Prove2me | Theorems.hex_9a.hex_3d.Thm_Formalism_MainNotions_G_CmpJ_stepInMem_mid
-- name    : Formalism.MainNotions.G.CmpJ.stepInMem_mid
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:38:47.330293+00:00
-- url     : https://prove2.me/theorems/9a3d6d08-60bf-5cc0-a1fe-cfc8d65110ef
-- title:
--   Cmp J: step In Mem mid
-- statement:
--   The Cmp J construction uses the step In Mem mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/MemAll.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/MemAll.lean#L37-L40

import Definitions.hex_b5.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_OneChartLev
import Definitions.hex_91.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_BadQNotOver
import Definitions.hex_25.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_MemAll
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} {p : ℕ}

theorem Formalism.MainNotions.G.CmpJ.stepInMem_mid (F : FormsTiedSym D u Ch chOf) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ D.R.m) (G : GAtP p) (X : MemStep F i h1 hi G)
    (h2 : i + 1 ≤ D.R.m) : stepInMem F i h1 hi G X =
      stepInMid F i h1 h2 G (X.dtMid h2) (X.locMid h2).cmpt (X.locMid h2).eC (X.locMid h2).loc (X.locMid h2).pos := by sorry
