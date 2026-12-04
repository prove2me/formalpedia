-- Prove2me | Theorems.hex_d7.hex_e2.Thm_GlobalTheory_CompanionTheory_BKDim_bkARightExact_of_core
-- name    : GlobalTheory.CompanionTheory.BKDim.bkARightExact_of_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:50:23.6011+00:00
-- url     : https://prove2.me/theorems/d7e2d1e8-530c-516b-85d5-5cb220d4b810
-- title:
--   BKDim: bk ARight Exact of core
-- statement:
--   The BKDim construction uses the bk ARight Exact of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BlochKatoDimensionRightExact.lean#L610-L643
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BlochKatoDimensionRightExact.lean#L610-L643

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_b6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SurjectiveHalf
import Definitions.hex_5e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTmulOneOfFrobFixedOfMemFilZero
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f2.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoDimensionRightExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim

theorem GlobalTheory.CompanionTheory.BKDim.bkARightExact_of_core {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
    (T : LocTied l P AI) (K : FinExt l)
    (h1 : ∀ (u : P.R.B) (w : P.R.BdR), ∃ (x : P.R.B) (y : P.R.BdR), y ∈ (P.PD K).Fil 0 ∧
      x - (P.PD K).φ x = u ∧ (P.PD K).ι x - y = w)
    (h5 : LocalSituation.TateFilteredInvariants (P.PD K)) (h6 : LocalSituation.contCore (P.PD K)) : LocalSituation.bkARightExact (P.PD K) := by sorry
