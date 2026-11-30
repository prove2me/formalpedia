-- Prove2me | Theorems.hex_da.hex_a6.Thm_GlobalTheory_SmallRankMass_transference_dual
-- name    : GlobalTheory.SmallRankMass.transference_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:00:14.651131+00:00
-- url     : https://prove2.me/theorems/daa68633-35f9-529c-8ecc-c0d1881b28ea
-- title:
--   Small Rank Mass: transference dual
-- statement:
--   The Small Rank Mass construction uses the transference dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBoundedBasis.lean#L14-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBoundedBasis.lean#L14-L49

import Mathlib
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_02.hex_3c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassTelescope
import Definitions.hex_7d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMassUpperBound
import Definitions.hex_4f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPositiveAdd
import Definitions.hex_64.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBoundedBasis
import Theorems.hex_b7.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_T0_transference_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Submodule
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg rdE)
open Formalism.MainNotions.StandardLattice (stdForm stdLat)
open Formalism.HermitianLatticesTheory (gmap isom genus)
open GlobalTheory GlobalTheory.SmallRankMass

theorem GlobalTheory.SmallRankMass.transference_dual {M : ℕ} (hM : 1 ≤ M)
    (D : Basis (Fin M) ℝ (EuclideanSpace ℝ (Fin M))) (lam : ℝ) (hlam : 0 < lam)
    (hmin : ∀ x ∈ span ℤ (Set.range D), x ≠ 0 → lam ≤ ‖x‖)
    (z : Fin M → EuclideanSpace ℝ (Fin M)) (hz : LinearIndependent ℝ z)
    (hzD : ∀ i j, ∃ m : ℤ, inner ℝ (z i) (D j) = m) :
    ∃ y : Fin M → EuclideanSpace ℝ (Fin M), LinearIndependent ℝ y ∧
      (∀ i j, ∃ m : ℤ, inner ℝ (y i) (D j) = m) ∧ ∀ i, ‖y i‖ ≤ 5 / 4 * (M / lam) := by sorry
