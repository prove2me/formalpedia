-- Prove2me | Theorems.hex_52.hex_70.Thm_GlobalTheory_CompanionTheory_RSEuler_hh_of_notMem
-- name    : GlobalTheory.CompanionTheory.RSEuler.hh_of_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:46.94309+00:00
-- url     : https://prove2.me/theorems/5270861b-2e1b-578d-b89a-b2b6219d2632
-- title:
--   RSEuler: hh of not Mem
-- statement:
--   The RSEuler construction uses the hh of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L208-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L208-L217

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
import Theorems.hex_6f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_hasSum_integral_finiteIdeleMeasure_of_invariant
import Theorems.hex_e4.hex_20.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteIdele_prod_local_mul
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Automorphic_GodementSection_mem_units_iff_ord_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (adeleAt finUnitAt finUnitsAt intUnitsAtS intUnitsAt
  hasSum_integral_finiteIdeleMeasure_of_invariant integral_finiteIdele_prod_local_mul
  mem_units_iff_ord_eq_zero)
open scoped NumberField.AdeleRing ValuativeRel ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RSEuler.hh_of_notMem {vOf : ℕ → Pl} (hv : ∀ v, vOf (pOf v) = v) {S : Finset Pl}
    {G : ∀ v : Pl, (Qv v)ˣ → ℂ} {σ : ℝ} (hG : Gd S G σ) {v : Pl} (h : v ∉ S) (e : ℕ) :
    hh vOf S G (pOf v) e = G v (unifUnit (Qv v) ^ e) := by sorry
