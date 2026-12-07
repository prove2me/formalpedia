-- Prove2me | Theorems.hex_b6.hex_81.Thm_GlobalTheory_CompanionTheory_RSEuler_Hf_eq
-- name    : GlobalTheory.CompanionTheory.RSEuler.Hf_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:41.81117+00:00
-- url     : https://prove2.me/theorems/b681e934-2c77-52d3-8678-dc81cd5146b0
-- title:
--   RSEuler: Hf eq
-- statement:
--   The RSEuler construction uses the Hf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L234-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L234-L273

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

theorem GlobalTheory.CompanionTheory.RSEuler.Hf_eq {vOf : ℕ → Pl} (hv : ∀ v, vOf (pOf v) = v)
    (hinj : Function.Injective pOf)
    (hsurj : ∀ p : ℕ, p.Prime → ∃ v, pOf v = p) {S : Finset Pl}
    {G : ∀ v : Pl, (Qv v)ˣ → ℂ} {σ : ℝ} (hG : Gd S G σ) (b : Afˣ) {m : ℕ} (hm : m ≠ 0)
    (hb : ∀ v, od b v = m.factorization (pOf v)) : Hf S G b = mulExt (hh vOf S G) m := by sorry
