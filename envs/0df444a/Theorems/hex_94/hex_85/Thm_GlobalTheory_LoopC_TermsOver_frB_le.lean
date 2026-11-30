-- Prove2me | Theorems.hex_94.hex_85.Thm_GlobalTheory_LoopC_TermsOver_frB_le
-- name    : GlobalTheory.LoopC.TermsOver.frB_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:40:03.221301+00:00
-- url     : https://prove2.me/theorems/94854d6e-c8e6-5760-a79f-af56d74bd4e7
-- title:
--   Terms Over: fr B le
-- statement:
--   The Terms Over construction uses the fr B le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountTermsGramClassOverSublattice.lean#L193-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountTermsGramClassOverSublattice.lean#L193-L226

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSqStatement
import Definitions.hex_00.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBoundStatement
import Definitions.hex_40.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSqStatement
import Definitions.hex_f9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.TermsOver

theorem GlobalTheory.LoopC.TermsOver.frB_le (D : D7) (s : ℕ) (N De Q Hh : ℝ) (hN0 : 0 ≤ N) (hDe : 1 ≤ De) (hQ0 : 0 ≤ Q) (hH : 1 ≤ Hh)
    (hN : N ^ 2 ≤ Hh) (hD : De ≤ Hh ^ 3) (hQ : Q ≤ Hh ^ 2) :
    frB D s N De Q ≤ N ^ (2 * D.R.rS) * De ^ D.R.rS * 9 ^ (s * D.R.f) *
      Hh ^ (9 * s + 9 * s * D.R.rS + 16 * D.R.rS ^ 2) := by sorry
