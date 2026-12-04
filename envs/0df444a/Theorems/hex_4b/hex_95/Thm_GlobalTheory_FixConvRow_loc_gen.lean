-- Prove2me | Theorems.hex_4b.hex_95.Thm_GlobalTheory_FixConvRow_loc_gen
-- name    : GlobalTheory.FixConvRow.loc_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:45:51.090132+00:00
-- url     : https://prove2.me/theorems/4b959cb0-3f85-5484-8663-75cfd7aee905
-- title:
--   Fix Conv Row: loc gen
-- statement:
--   The Fix Conv Row construction uses the loc gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedConvOfIntegralFlagLattice.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedConvOfIntegralFlagLattice.lean#L14-L23

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotDvdAbsNormDifferent
import Definitions.hex_b2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalGen
import Definitions.hex_86.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedConvOfIntegralFlagLattice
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
noncomputable section
open GlobalTheory GlobalTheory.FixConvRow

theorem GlobalTheory.FixConvRow.loc_gen {E : Type} [Field E] [NumberField E] (P : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    (J : Ideal (𝓞 E)) (hJ : J ≠ ⊥) :
    ∃ d ∈ J, d ≠ 0 ∧ ∃ s, s ∉ P.asIdeal ∧ ∀ y ∈ J, ∃ o : 𝓞 E, s * y = o * d := by sorry
