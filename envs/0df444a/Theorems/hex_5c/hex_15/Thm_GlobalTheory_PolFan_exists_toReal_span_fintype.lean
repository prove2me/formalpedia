-- Prove2me | Theorems.hex_5c.hex_15.Thm_GlobalTheory_PolFan_exists_toReal_span_fintype
-- name    : GlobalTheory.PolFan.exists_toReal_span_fintype
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:58:15.723125+00:00
-- url     : https://prove2.me/theorems/5c1594e1-5a7c-588a-ad33-8a8ae4692723
-- title:
--   Pol Fan: exists to Real span fintype
-- statement:
--   The Pol Fan construction uses the exists to Real span fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRealBilinFormEqSumAdditiveImageIntForms.lean#L7-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRealBilinFormEqSumAdditiveImageIntForms.lean#L7-L52

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_3c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealBilinFormEqSumAdditiveImageIntForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.exists_toReal_span_fintype {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (B : L →ₗ[ℤ] L →ₗ[ℤ] ℝ) : ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (Q : κ → LinearMap.BilinForm ℤ L),
      B = ∑ j, w j • toReal (Q j) ∧ ∀ j, ∃ g : ℝ →+ ℝ, ∀ y z, (Q j y z : ℝ) = g (B y z) := by sorry
