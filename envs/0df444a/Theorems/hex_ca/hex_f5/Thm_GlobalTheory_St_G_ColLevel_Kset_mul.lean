-- Prove2me | Theorems.hex_ca.hex_f5.Thm_GlobalTheory_St_G_ColLevel_Kset_mul
-- name    : GlobalTheory.St.G.ColLevel.Kset_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:17:19.809255+00:00
-- url     : https://prove2.me/theorems/caf5b3a1-64bb-516a-b6b8-56dacee3669a
-- title:
--   Col Level: Kset mul
-- statement:
--   The Col Level construction uses the Kset mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemColumnLevelIffMemLinkedFrameLevel.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemColumnLevelIffMemLinkedFrameLevel.lean#L122-L125

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
variable (I : AutInst)
variable {I}

theorem GlobalTheory.St.G.ColLevel.Kset_mul {a b : I.Gf} (ha : a ∈ I.Kset) (hb : b ∈ I.Kset) : a * b ∈ I.Kset := by sorry
