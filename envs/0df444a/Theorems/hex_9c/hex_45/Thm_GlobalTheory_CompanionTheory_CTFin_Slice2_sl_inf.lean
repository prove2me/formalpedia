-- Prove2me | Theorems.hex_9c.hex_45.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_sl_inf
-- name    : GlobalTheory.CompanionTheory.CTFin.Slice2.sl_inf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:48.866033+00:00
-- url     : https://prove2.me/theorems/9c45f0dd-1f5b-5f33-8a85-a4837f206bc7
-- title:
--   Slice2: sl inf
-- statement:
--   The Slice2 construction uses the sl inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermAuxiliaryStatementB.lean#L279-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermAuxiliaryStatementB.lean#L279-L284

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

theorem GlobalTheory.CompanionTheory.CTFin.Slice2.sl_inf (F : Sm E (r + s)) (m₁ : GA E r) (t : GL (Fin (r + s)) (Af E)) (κ : Kinf E (r + s)) (g : GA E s)
    (y : GL (Fin s) (Cinf E)) :
    (sl F m₁ t κ).1 (g * infGL E s y) = F.1 (lev (Ad E) r s (m₁, g) * finGL E (r + s) t *
      infGL E (r + s) (lev (Cinf E) r s (1, y) * Unitary.toUnits κ)) := by sorry
