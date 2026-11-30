-- Prove2me | Theorems.hex_b6.hex_b2.Thm_Formalism_MainNotions_RamifiedCoefficientChains_stmt_of_stepsAdm
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.stmt_of_stepsAdm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:45:44.930276+00:00
-- url     : https://prove2.me/theorems/b6b284f0-175c-45b0-a42d-a3509eb8100c
-- title:
--   Ramified Coefficient Chains: stmt of steps Adm
-- statement:
--   The Ramified Coefficient Chains construction uses the stmt of steps Adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeFiniteCohomologyGeneratorBound.lean#L327-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeFiniteCohomologyGeneratorBound.lean#L327-L331

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.RamifiedCoefficientChains.stmt_of_stepsAdm (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (CR CA CB CK : ℝ) (hS : admitted D HW F Cm CR CA CB CK → localLiftingConditionsGlobal D HW F) : Stmt D HW F Cm 25 CR CA CB CK := by sorry
