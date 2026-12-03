-- Prove2me | Theorems.hex_80.hex_2b.Thm_GlobalTheory_GaussExt_exists_ext_compl
-- name    : GlobalTheory.GaussExt.exists_ext_compl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:41:02.744209+00:00
-- url     : https://prove2.me/theorems/802b6574-9e2b-5b17-9e4d-4035a9bdb02a
-- title:
--   Gauss Ext: exists ext compl
-- statement:
--   The Gauss Ext construction uses the exists ext compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaussNormExtensionAcris.lean#L64-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaussNormExtensionAcris.lean#L64-L135

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_8f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorGaussNormUltrametricStatement
import Definitions.hex_05.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorGaussNormMulStatement
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZeroStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaussExt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Filter Topology
open scoped Formalism.Per

theorem GlobalTheory.GaussExt.exists_ext_compl {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : ℕ) (N : A → ℝ)
    (h0 : ∀ x, 0 ≤ N x ∧ N x ≤ 1)
    (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) (hneg : ∀ x, N (-x) = N x)
    (hmul : ∀ x y, N (x * y) = N x * N y) (hp : N p < 1)
    (hd : ∀ (x : B) (k : ℕ), ∃ (s : A) (z : B), x = f s + (p : B) ^ k * z)
    (hr : ∀ (s : A) (k : ℕ), (p : B) ^ k ∣ f s → (p : A) ^ k ∣ s) :
    ∃ N' : B → ℝ, (∀ x, 0 ≤ N' x ∧ N' x ≤ 1) ∧ (∀ x y, N' (x + y) ≤ max (N' x) (N' y)) ∧
      (∀ x, N' (-x) = N' x) ∧ (∀ x y, N' (x * y) = N' x * N' y) ∧ ∀ a, N' (f a) = N a := by sorry
