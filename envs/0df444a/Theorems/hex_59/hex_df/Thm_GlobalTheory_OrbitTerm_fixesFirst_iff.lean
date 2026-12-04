-- Prove2me | Theorems.hex_59.hex_df.Thm_GlobalTheory_OrbitTerm_fixesFirst_iff
-- name    : GlobalTheory.OrbitTerm.fixesFirst_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:30:45.080552+00:00
-- url     : https://prove2.me/theorems/59dfbc05-e749-5a28-b64d-4caac8065e00
-- title:
--   Orbit Term: fixes First iff
-- statement:
--   The Orbit Term construction uses the fixes First iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSinglePairOrbitContribution.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSinglePairOrbitContribution.lean#L71-L76

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_aa.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeftStatement
import Definitions.hex_20.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetNormSqEqOneOfMemLatticeAutStatement
import Definitions.hex_6b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureInterTranslateEqZeroOfCovolumeStatement
import Definitions.hex_11.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGLStatement
import Definitions.hex_59.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfiniteLatticeCovolumeSplitLatticeProdStatement
import Definitions.hex_a1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeCovolumeInverseIdealStatement
import Definitions.hex_9f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalDomainEmbeddedRowsLatticeStatement
import Definitions.hex_41.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralIoiCompConstDivChangeOfVarStatement
import Definitions.hex_5f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLatticeAutSplitIffFirstColSingleStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDualStatement
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_89.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalFormsStatement
import Definitions.hex_cf.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSinglePairOrbitContribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.OrbitTerm.fixesFirst_iff {k : ℕ} (x : MatInf E (k + 1)) :
    FixesFirst x ↔ ∀ w, Matrix.of (x w) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by sorry
