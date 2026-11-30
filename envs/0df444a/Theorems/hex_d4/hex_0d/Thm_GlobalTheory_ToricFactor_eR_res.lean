-- Prove2me | Theorems.hex_d4.hex_0d.Thm_GlobalTheory_ToricFactor_eR_res
-- name    : GlobalTheory.ToricFactor.eR_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:28:12.265221+00:00
-- url     : https://prove2.me/theorems/d40d3f03-5ea8-52b2-ab87-5322917cc3a0
-- title:
--   Toric Factor: e R res
-- statement:
--   The Toric Factor construction uses the e R res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L112-L125

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
open MvPolynomial

theorem GlobalTheory.ToricFactor.eR_res {σ k : Type} [Field k] (a : σ) (x : kˣ) {n : ℕ} (hn : 0 < n) (hn0 : (n : k) = 0) :
    ∃ (u : MvPolynomial σ k) (e : ℕ), constantCoeff u ≠ 0 ∧ e ≤ 2 ∧
      (1 - C (x : k) * (1 + X a)) * (1 - C ((x⁻¹ : kˣ) : k) * (1 + X a) ^ (n - 1)) = u * X a ^ e := by sorry
