-- Prove2me | Theorems.hex_ba.hex_d0.Thm_GlobalTheory_freqNonneg_of_thickBdd
-- name    : GlobalTheory.freqNonneg_of_thickBdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:46:52.789722+00:00
-- url     : https://prove2.me/theorems/bad0e375-a0ec-588c-9869-73c29c25af9a
-- title:
--   Global Theory: freq Nonneg of thick Bdd
-- statement:
--   The Global Theory construction uses the freq Nonneg of thick Bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KoecherPrincipleFlagDomainFrequenciesNonneg.lean#L128-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KoecherPrincipleFlagDomainFrequenciesNonneg.lean#L128-L211

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_f0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FjCauchyBound
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_ad.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bNormHolds
import Definitions.hex_0e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KoecherPrincipleFlagDomainFrequenciesNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom Filter Topology
open GlobalTheory
open Koecher FjCauchy

theorem GlobalTheory.freqNonneg_of_thickBdd : OrbitThickSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (X : Data E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ), 1 < Module.finrank ℚ E / 2 → X.IsSec la P →
    ThickBdd X (X.pnorm la P) → FreqNonneg X la P := by sorry
