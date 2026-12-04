-- Prove2me | Theorems.hex_ae.hex_72.Thm_GlobalTheory_ClassRestObj_defClassRest
-- name    : GlobalTheory.ClassRestObj.defClassRest
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:27:49.989081+00:00
-- url     : https://prove2.me/theorems/ae7268a0-50c9-50bc-a8f5-ec1293a94952
-- title:
--   Class Rest Obj: def Class Rest
-- statement:
--   The Class Rest Obj construction uses the def Class Rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeStabilizerDoubleCosetsClassRestMass.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeStabilizerDoubleCosetsClassRestMass.lean#L10-L17

import Mathlib
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoubleCosetsMassLevel
import Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefClassDecompIff
import Definitions.hex_1b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeStabilizerDoubleCosetsClassRestMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRestObj

theorem GlobalTheory.ClassRestObj.defClassRest : ∀ D : D7, DefClassRest D := by sorry
