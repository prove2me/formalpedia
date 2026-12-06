-- Prove2me | Theorems.hex_c9.hex_12.Thm_PositivityTheory_Rg_BcB_F_Inert_ExistsNonSplitPlace_exists_not_isSplitAt
-- name    : PositivityTheory.Rg.BcB.F.Inert.ExistsNonSplitPlace.exists_not_isSplitAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:53:58.140488+00:00
-- url     : https://prove2.me/theorems/c9120367-fbc5-5e29-bfcc-5e45280ea7e9
-- title:
--   Exists Non Split Place: exists not is Split At
-- statement:
--   The Exists Non Split Place construction uses the exists not is Split At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertFrames/InertB.lean#L26-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertFrames/InertB.lean#L26-L56

import Definitions.hex_08.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
import Definitions.hex_65.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRSplit
import Definitions.hex_27.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDegreeOnePrimeNotSplitsCompletely
import Definitions.hex_f1.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_InertB
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Inert
open PositivityTheory.Rg.BcB.F.Inert.ExistsNonSplitPlace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.F.Inert.ExistsNonSplitPlace.exists_not_isSplitAt (B : Set (Pl E)) (hB : B.Finite) : ∃ w : Pl E, w ∉ B ∧ ¬ IsSplitAt w := by sorry
