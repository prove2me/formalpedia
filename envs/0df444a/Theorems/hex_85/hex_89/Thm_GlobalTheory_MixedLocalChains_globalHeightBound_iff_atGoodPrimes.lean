-- Prove2me | Theorems.hex_85.hex_89.Thm_GlobalTheory_MixedLocalChains_globalHeightBound_iff_atGoodPrimes
-- name    : GlobalTheory.MixedLocalChains.globalHeightBound_iff_atGoodPrimes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:05:30.23752+00:00
-- url     : https://prove2.me/theorems/8589d6dc-cd21-5aba-8154-5ca11812ae0e
-- title:
--   Mixed Local Chains: global Height Bound iff at Good Primes
-- statement:
--   The Mixed Local Chains construction uses the global Height Bound iff at Good Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GlobalHeightBoundIffAtGoodPrimes.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GlobalHeightBoundIffAtGoodPrimes.lean#L76-L78

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.MixedLocalChains

theorem GlobalTheory.MixedLocalChains.globalHeightBound_iff_atGoodPrimes {D : D7} (Y : ShimX D.what₂.Tau) : GlobalTheory.CovHt.DeRhamMinusHodgeTateGoodPrimesAt Y ↔
    ∀ p : ℕ, p.Prime → p ≠ 2 → UnramE D p → p ∉ Y.lev → GlobAt Y p := by sorry
