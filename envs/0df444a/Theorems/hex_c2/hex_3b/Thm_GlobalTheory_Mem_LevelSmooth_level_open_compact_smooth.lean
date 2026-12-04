-- Prove2me | Theorems.hex_c2.hex_3b.Thm_GlobalTheory_Mem_LevelSmooth_level_open_compact_smooth
-- name    : GlobalTheory.Mem.LevelSmooth.level_open_compact_smooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:49:54.684512+00:00
-- url     : https://prove2.me/theorems/c23bbc0b-16f5-599c-b650-c08b93b364e1
-- title:
--   Level Smooth: level open compact smooth
-- statement:
--   The Level Smooth construction uses the level open compact smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelOpenCompactSmooth.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelOpenCompactSmooth.lean#L11-L18

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFiniteOfHcFinite
import Definitions.hex_ed.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelOpenCompactSmooth
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevelSmooth

theorem GlobalTheory.Mem.LevelSmooth.level_open_compact_smooth (D : D7) (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : LevDat D.host.E ℂ V.rank) :
    IsOpen (((lev D.sp.cm V.gram β L).comap (finE V) : Subgroup (GA D V)) : Set (GA D V)) ∧
    IsCompact ((levA V (lev D.sp.cm V.gram β L) : Subgroup (GA D V)) : Set (GA D V)) ∧
    levS V β L ⊆ (GfC V : Set (GA D V)) ∧
    ∃ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) ∧
      ∀ k ∈ U, k ∈ GfC V → k ∈ levS V β L ∧ levChi V β L k = 1 := by sorry
