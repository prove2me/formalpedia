-- Prove2me | Theorems.hex_b2.hex_49.Thm_GlobalTheory_CrysPrism_CompPP_Wit_lpow
-- name    : GlobalTheory.CrysPrism.CompPP.Wit.lpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:32.949237+00:00
-- url     : https://prove2.me/theorems/b24965d3-2861-55d9-aa29-4265df19c2da
-- title:
--   Wit: lpow
-- statement:
--   The Wit construction uses the lpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteDividedTwoVariableSubring.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteDividedTwoVariableSubring.lean#L61-L68

import Mathlib
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSetStatement
import Definitions.hex_44.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteDividedTwoVariableSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.CompPP
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
  [Module.Free ℤ_[l] O] {K : Type} [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
variable (t : Wq l a →ₐ[ℤ_[l]] O) (e : ℕ)
omit [Module.Free ℤ_[l] O]

theorem GlobalTheory.CrysPrism.CompPP.Wit.lpow {G : ZMod a → K⟦X⟧⟦X⟧} {v : ℕ × ℕ → Wq l a} (hG : Wit t e G v) (k : ℕ) :
    Wit t e ((l : ZMod a → K⟦X⟧⟦X⟧) ^ k * G) (fun p => (l : Wq l a) ^ k * v p) := by sorry
