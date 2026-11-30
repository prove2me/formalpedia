-- Prove2me | Theorems.hex_a7.hex_c5.Thm_LateralTheory_EtaleFoundations_chZ_cob_left
-- name    : LateralTheory.EtaleFoundations.chZ_cob_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:25.507432+00:00
-- url     : https://prove2.me/theorems/a7c56952-aa20-5940-aa84-aa1aad82d1a6
-- title:
--   Etale Foundations: ch Z cob left
-- statement:
--   The Etale Foundations construction uses the ch Z cob left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupCochainExistsForPairing.lean#L118-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupCochainExistsForPairing.lean#L118-L128

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a0.hex_5b.Def_Development_EtaleCohomology_TateTwists_EtaleCupCompatibleWithCoefficientMapsOfSpec
import Definitions.hex_98.hex_63.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupCochainExistsForPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
variable (h1 : EtaleAlexanderWhitneyCupCochainExistsForPairing) (h2 : EtaleAlexanderWhitneyCupUniqueBiadditive) (h3 : EtaleAlexanderWhitneyCupLeibnizRule)
  {R : Type} [CommRing R] {I J K : Cx R} (μ : Pair I J K) (E : Spc) {n m k : ℤ} (hk : n + m = k)

theorem LateralTheory.EtaleFoundations.chZ_cob_left (α : Cocycle ((chains R).obj E) I n) (β : Cocycle ((chains R).obj E) J m)
    (hα : α ∈ coboundaries _ _ n) : chZ h1 h2 h3 μ E hk α β ∈ coboundaries _ _ k := by sorry
