-- Prove2me | Theorems.hex_a3.hex_d1.Thm_GlobalTheory_KeyRel_tri_comp
-- name    : GlobalTheory.KeyRel.tri_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:44:00.913164+00:00
-- url     : https://prove2.me/theorems/a3d17ec7-75ad-5842-b506-7bcbc5cc5ebb
-- title:
--   Key Rel: tri comp
-- statement:
--   The Key Rel construction uses the tri comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowDoubleCosetInnerDataOneRationalClass.lean#L283-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowDoubleCosetInnerDataOneRationalClass.lean#L283-L293

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowDoubleCosetEqIffIsometriesStatement
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KeyRel
variable {D : D7}

theorem GlobalTheory.KeyRel.tri_comp {T T' T'' : D.host.E} {P : LFlag (VS D) D.R.rS T} {Q : LFlag (VS D) D.R.rS T'}
    {R : LFlag (VS D) D.R.rS T''} {φ ψ : GV D}
    (hφ : ∀ a : Fin (D.R.rS + 1), φ (frame P a) - frame Q a ∈ Xflag Q a.val)
    (hψ : ∀ a : Fin (D.R.rS + 1), ψ (frame Q a) - frame R a ∈ Xflag R a.val) :
    ∀ a : Fin (D.R.rS + 1), (ψ * φ) (frame P a) - frame R a ∈ Xflag R a.val := by sorry
