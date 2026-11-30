-- Prove2me | Theorems.hex_bb.hex_ae.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_sl_level
-- name    : GlobalTheory.CompanionTheory.CTFin.Slice2.sl_level
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:19:47.11789+00:00
-- url     : https://prove2.me/theorems/bbae3fb6-0943-5f90-9725-1b3af8739b77
-- title:
--   Slice2: sl level
-- statement:
--   The Slice2 construction uses the sl level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermAuxiliaryStatementB.lean#L310-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermAuxiliaryStatementB.lean#L310-L334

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

theorem GlobalTheory.CompanionTheory.CTFin.Slice2.sl_level (F : Sm E (r + s)) {L : Subgroup (GL (Fin (r + s)) (Af E))}
    (a3 : ∀ k ∈ L, finRep E (r + s) k F = F) (m₁ : GA E r) (t : GL (Fin (r + s)) (Af E)) (κ : Kinf E (r + s))
    (k : GL (Fin s) (Af E)) (hk : k ∈ L₂ r L t) : finRep E s k (sl F m₁ t κ) = sl F m₁ t κ := by sorry
