-- Prove2me | Theorems.hex_77.hex_97.Thm_GlobalTheory_St_G_genusMatch_holds
-- name    : GlobalTheory.St.G.genusMatch_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:19:47.624261+00:00
-- url     : https://prove2.me/theorems/77978bf5-6df3-577f-843f-fabce796efb1
-- title:
--   G: genus Match holds
-- statement:
--   The G construction uses the genus Match holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenusMatchHolds.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenusMatchHolds.lean#L17-L25

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_4d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticesLevelOneGenusStatement
import Definitions.hex_63.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedColumnLatticeHasLevelAndDualGeneratorStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFacts
import Definitions.hex_f3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepLevelTLat
import Definitions.hex_e0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusMatchHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G

theorem GlobalTheory.St.G.genusMatch_holds : ∀ (D : D7) (F : ∀ u, Formalism.L2.Forms.Forms0 D u), GenusMatch D F := by sorry
