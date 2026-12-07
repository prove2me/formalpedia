-- Prove2me | Theorems.hex_a3.hex_60.Thm_GlobalTheory_BKReal_EhatShift_map_mem_FilV
-- name    : GlobalTheory.BKReal.EhatShift.map_mem_FilV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:28.062531+00:00
-- url     : https://prove2.me/theorems/a3608598-375e-5b30-aec5-313579a8f45d
-- title:
--   Ehat Shift: map mem Fil V
-- statement:
--   The Ehat Shift construction uses the map mem Fil V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinMulBijectiveShiftsFiltrationV.lean#L101-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinMulBijectiveShiftsFiltrationV.lean#L101-L109

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealPowerMembershipDivisible
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_9d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinMulBijectiveShiftsFiltrationV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.EhatShift
variable {l : ℕ} [Fact l.Prime]
variable {Pl : LocPrime l} {AI : LocAinf l Pl} (Td : LocTied l Pl AI)
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]

theorem GlobalTheory.BKReal.EhatShift.map_mem_FilV (K : FinExt l) (j k : ℤ) (g : Pl.R.BdR →ₗ[ℚ_[l]] Pl.R.BdR)
    (hg : ∀ b ∈ (Pl.PD K).Fil j, g b ∈ (Pl.PD K).Fil k) (x : V ⊗[ℚ_[l]] Pl.R.BdR)
    (hx : x ∈ FilV (Pl.PD K) (LL := LL) (V := V) j) :
    AlgebraTensorModule.map (LinearMap.id : V →ₗ[LL] V) g x ∈ FilV (Pl.PD K) (LL := LL) (V := V) k := by sorry
