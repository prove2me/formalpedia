-- Prove2me | Theorems.hex_61.hex_66.Thm_P2M_GlobalTheory_RatLocMove_isLattice_gmap__c879208f2bec
-- name    : P2M_GlobalTheory_RatLocMove_isLattice_gmap__c879208f2bec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:23.545145+00:00
-- url     : https://prove2.me/theorems/616619d3-8628-5fc1-8672-cae45b695180
-- title:
--   P2 M Global Theory Rat Loc Move is Lattice gmap  c879208f2bec: P2 M Global Theory Rat Loc Move is Lattice gmap  c879208f2bec
-- statement:
--   The P2 M Global Theory Rat Loc Move is Lattice gmap  c879208f2bec construction uses the P2 M Global Theory Rat Loc Move is Lattice gmap  c879208f2bec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalAutomorphismLocalExtensionMovesLattices.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalAutomorphismLocalExtensionMovesLattices.lean#L21-L26

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_ae.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsComplementUnitaryMulActionLocalInnerDatumStatement
import Definitions.hex_f5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryComplementMovesLocalTermsWithDataStatement
import Definitions.hex_14.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalAutomorphismLocalExtensionMovesLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatLocMove
variable {D : D7}

theorem P2M_GlobalTheory_RatLocMove_isLattice_gmap__c879208f2bec (g : GV D) (A : LV D) (hA : Submodule.IsLattice D.host.E A) :
    Submodule.IsLattice D.host.E (Formalism.HermitianLatticesTheory.gmap g A) := by sorry

alias «GlobalTheory».«RatLocMove».«isLattice_gmap'» := P2M_GlobalTheory_RatLocMove_isLattice_gmap__c879208f2bec
