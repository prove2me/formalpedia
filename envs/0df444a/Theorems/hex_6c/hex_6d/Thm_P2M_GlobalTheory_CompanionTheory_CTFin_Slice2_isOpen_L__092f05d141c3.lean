-- Prove2me | Theorems.hex_6c.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_CTFin_Slice2_isOpen_L__092f05d141c3
-- name    : P2M_GlobalTheory_CompanionTheory_CTFin_Slice2_isOpen_L__092f05d141c3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:49.834002+00:00
-- url     : https://prove2.me/theorems/6c6dd829-b93e-5f76-a6fb-fbcedd736e21
-- title:
--   P2 M Global Theory Companion Theory CTFin Slice2 is Open L  092f05d141c3: P2 M Global Theory Companion Theory CTFin Slice2 is Open L  092f05d141c3
-- statement:
--   The P2 M Global Theory Companion Theory CTFin Slice2 is Open L  092f05d141c3 construction uses the P2 M Global Theory Companion Theory CTFin Slice2 is Open L  092f05d141c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermAuxiliaryStatementB.lean#L304-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermAuxiliaryStatementB.lean#L304-L308

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice2
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_CTFin_Slice2_isOpen_L__092f05d141c3 {L : Subgroup (GL (Fin (r + s)) (Af E))} (hL : IsOpen (L : Set (GL (Fin (r + s)) (Af E))))
    (t : GL (Fin (r + s)) (Af E)) : IsOpen (L₂ r L t : Set (GL (Fin s) (Af E))) := by sorry

alias «GlobalTheory».«CompanionTheory».«CTFin».«Slice2».«isOpen_L₂» := P2M_GlobalTheory_CompanionTheory_CTFin_Slice2_isOpen_L__092f05d141c3
