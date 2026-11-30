-- Prove2me | Theorems.hex_75.hex_cf.Thm_P2M_GlobalTheory_CompanionTheory_SatakeBound_lie_comm__bb510d10a4af
-- name    : P2M_GlobalTheory_CompanionTheory_SatakeBound_lie_comm__bb510d10a4af
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:53:07.166063+00:00
-- url     : https://prove2.me/theorems/75cfbff4-a390-5ffe-81b1-6174a14bb1b9
-- title:
--   P2 M Global Theory Companion Theory Satake Bound lie comm  bb510d10a4af: P2 M Global Theory Companion Theory Satake Bound lie comm  bb510d10a4af
-- statement:
--   The P2 M Global Theory Companion Theory Satake Bound lie comm  bb510d10a4af construction uses the P2 M Global Theory Companion Theory Satake Bound lie comm  bb510d10a4af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTranslateNeZero.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTranslateNeZero.lean#L50-L52

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_2c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitAdelicMatrixLocalComponentStatement
import Definitions.hex_62.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTranslateNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_SatakeBound_lie_comm__bb510d10a4af (X : Lie E a) (k : GL (Fin a) (Af E)) :
    act (.lie X : Op E a) * finRep E a k = finRep E a k * act (.lie X : Op E a) := by sorry

alias «GlobalTheory».«CompanionTheory».«SatakeBound».«lie_comm'» := P2M_GlobalTheory_CompanionTheory_SatakeBound_lie_comm__bb510d10a4af
