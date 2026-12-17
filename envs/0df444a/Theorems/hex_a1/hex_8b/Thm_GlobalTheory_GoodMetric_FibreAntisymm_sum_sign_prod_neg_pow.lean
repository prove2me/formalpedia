-- Prove2me | Theorems.hex_a1.hex_8b.Thm_GlobalTheory_GoodMetric_FibreAntisymm_sum_sign_prod_neg_pow
-- name    : GlobalTheory.GoodMetric.FibreAntisymm.sum_sign_prod_neg_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:52:14.025582+00:00
-- url     : https://prove2.me/theorems/a18b9c64-3697-5d4a-bb7d-3db224b11235
-- title:
--   Fibre Antisymm: sum sign prod neg pow
-- statement:
--   The Fibre Antisymm construction uses the sum sign prod neg pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AntisymmChernRootsMulFibrePoint.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AntisymmChernRootsMulFibrePoint.lean#L43-L59

import Mathlib
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_9a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernRenameBlockPerm
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmChernRootsMulFibrePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.FibreAntisymm
open GlobalTheory.GoodMetric

theorem GlobalTheory.GoodMetric.FibreAntisymm.sum_sign_prod_neg_pow {R : Type*} [CommRing R] {N : ℕ} (v : Fin N → R) :
    (∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) * ∏ i : Fin N, (-v (σ i)) ^ (N - 1 - (i : ℕ))) =
      ∏ j : Fin N, ∏ i ∈ Finset.Iio j, (v j - v i) := by sorry
