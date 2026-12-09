-- Prove2me | Theorems.hex_58.hex_a0.Thm_GlobalTheory_MajHarnack_real_bound
-- name    : GlobalTheory.MajHarnack.real_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:45:14.081536+00:00
-- url     : https://prove2.me/theorems/58a0a780-8175-5db4-a7b8-2c3898dcf403
-- title:
--   Maj Harnack: real bound
-- statement:
--   The Maj Harnack construction uses the real bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L81-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L81-L97

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_e6.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_real_bound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory GlobalTheory.MajHarnack

theorem GlobalTheory.MajHarnack.real_bound {a b p q ρ d m s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hρ : 0 ≤ ρ) (hd : 0 ≤ d) (hm : 0 < m) (hρd : ρ ^ 2 * (d + 4 * m) = d) (hba : b ≤ ρ * a)
    (hs : s = a ^ 2 - b ^ 2) (hs' : s ≤ p * a + q * b) :
    2 * s - (p ^ 2 - q ^ 2) ≤ (2 + d / m) * (p ^ 2 + q ^ 2) := by sorry
