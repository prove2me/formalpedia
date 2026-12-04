-- Prove2me | Theorems.hex_bd.hex_36.Thm_P2M_GlobalTheory_LcImage_exists_mem_Y__Lc_cls_eq_c14f70af0948
-- name    : P2M_GlobalTheory_LcImage_exists_mem_Y__Lc_cls_eq_c14f70af0948
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:13:01.188406+00:00
-- url     : https://prove2.me/theorems/bd363d5b-7dd0-5b3a-9308-12e37796a756
-- title:
--   P2 M Global Theory Lc Image exists mem Y  Lc cls eq c14f70af0948: P2 M Global Theory Lc Image exists mem Y  Lc cls eq c14f70af0948
-- statement:
--   The P2 M Global Theory Lc Image exists mem Y  Lc cls eq c14f70af0948 construction uses the P2 M Global Theory Lc Image exists mem Y  Lc cls eq c14f70af0948 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemTameDescentClassEqOfPowMem.lean#L46-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemTameDescentClassEqOfPowMem.lean#L46-L75

import Mathlib
import Definitions.hex_69.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentMonodromyImageValuationStatement
import Definitions.hex_99.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDivisibilityOfDescentDatumStatement
import Definitions.hex_9f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemTameDescentClassEqOfPowMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LcImage
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction

theorem P2M_GlobalTheory_LcImage_exists_mem_Y__Lc_cls_eq_c14f70af0948 : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H) (U : Finset ℤ) (N : ℕ), D.jumps ⊆ U → U ⊆ Finset.Icc (-(η : ℤ)) H → U.card ≤ N + 1 → η < H → H + η < l → 10 * H + 2 ≤ l → ∀ c : ℕ, ∀ w ∈ D.Zl, (l : K) ^ c • D.Lc w ∈ D.Z → ∃ y ∈ D.Y', D.Lc (D.cls y) = (l : K) ^ (c + η + (N + 1) * η) • D.Lc w := by sorry

alias «GlobalTheory».«LcImage».«exists_mem_Y'_Lc_cls_eq» := P2M_GlobalTheory_LcImage_exists_mem_Y__Lc_cls_eq_c14f70af0948
