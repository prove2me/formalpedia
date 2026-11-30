-- Prove2me | Theorems.hex_69.hex_7f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lattice_bounds_of_three_parts
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.lattice_bounds_of_three_parts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:36:31.234992+00:00
-- url     : https://prove2.me/theorems/697f6feb-01f3-5729-9dca-0bf2c956cd1b
-- title:
--   S9: lattice bounds of three parts
-- statement:
--   The S9 construction uses the lattice bounds of three parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L567-L570
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L567-L570

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.lattice_bounds_of_three_parts (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h12 : cocyclesToWachVectorsBoundAtGoodExtensions D HW F) (h36 : wachVectorSubmoduleChainBoundAtGoodExtensions D HW F) (hR : rhoLift D HW F) : localLiftingConditionsGlobal D HW F := by sorry
