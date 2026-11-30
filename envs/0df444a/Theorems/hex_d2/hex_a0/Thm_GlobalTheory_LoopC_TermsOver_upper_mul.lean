-- Prove2me | Theorems.hex_d2.hex_a0.Thm_GlobalTheory_LoopC_TermsOver_upper_mul
-- name    : GlobalTheory.LoopC.TermsOver.upper_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:40:19.815339+00:00
-- url     : https://prove2.me/theorems/d2a0fd34-0978-5f74-bee0-5a11df15575a
-- title:
--   Terms Over: upper mul
-- statement:
--   The Terms Over construction uses the upper mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountTermsGramClassOverSublattice.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountTermsGramClassOverSublattice.lean#L50-L55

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

theorem GlobalTheory.LoopC.TermsOver.upper_mul {R : Type} [CommRing R] {n : ℕ} (B B' : Matrix (Fin n) (Fin n) R)
    (h0 : ∀ a b, b < a → B a b = 0) (h1 : ∀ a, B a a = 1)
    (h0' : ∀ a b, b < a → B' a b = 0) (h1' : ∀ a, B' a a = 1) :
    (∀ a b, b < a → (B * B') a b = 0) ∧ (∀ a, (B * B') a a = 1) := by sorry
