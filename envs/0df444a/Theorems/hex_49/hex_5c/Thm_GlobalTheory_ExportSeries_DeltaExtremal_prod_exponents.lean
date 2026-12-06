-- Prove2me | Theorems.hex_49.hex_5c.Thm_GlobalTheory_ExportSeries_DeltaExtremal_prod_exponents
-- name    : GlobalTheory.ExportSeries.DeltaExtremal.prod_exponents
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:15:18.32691+00:00
-- url     : https://prove2.me/theorems/495c19a9-6ad9-5bbd-bea6-3c33a6f58f95
-- title:
--   Delta Extremal: prod exponents
-- statement:
--   The Delta Extremal construction uses the prod exponents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FockMinorProductEqSignDualWeylExtremalVector.lean#L82-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FockMinorProductEqSignDualWeylExtremalVector.lean#L82-L151

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_4d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenMDetNeZeroOfNontrivial
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockMinorProductEqSignDualWeylExtremalVector
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DeltaExtremal
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.ExportSeries.DeltaExtremal.prod_exponents {n p q : ℕ} (ap am : ℕ → ℕ) (c : ℤ) (lam : DomWeight n) (hle : p + q ≤ n)
    (hl : ∀ i : Fin n, lam.w i = (if i.val < p then (ap i : ℤ) else if n - q ≤ i.val then -(am (n - 1 - i) : ℤ) else 0) + c)
    (L : ℕ → ℂ) (h0 : L 0 = 1) (hd : L n ≠ 0) :
    L n ^ c * ((∏ i ∈ Finset.range p, L (i + 1) ^ (ap i - if i + 1 < p then ap (i + 1) else 0)) *
      ∏ i ∈ Finset.range q, (L (n - (i + 1)) * (L n)⁻¹) ^ (am i - if i + 1 < q then am (i + 1) else 0)) =
    L n ^ lam.detShift * ∏ s : Fin n, L (s + 1) ^ (lam.natW s - Formalism.GradedWeylDivisibility.nuNext lam.natW s) := by sorry
