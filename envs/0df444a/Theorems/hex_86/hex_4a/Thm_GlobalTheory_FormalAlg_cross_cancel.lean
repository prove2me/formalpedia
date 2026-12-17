-- Prove2me | Theorems.hex_86.hex_4a.Thm_GlobalTheory_FormalAlg_cross_cancel
-- name    : GlobalTheory.FormalAlg.cross_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:22.867493+00:00
-- url     : https://prove2.me/theorems/864a08e1-7769-5a53-8bde-fc9686de32c6
-- title:
--   Formal Alg: cross cancel
-- statement:
--   The Formal Alg construction uses the cross cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoAlgebraisedPowersCompatible.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoAlgebraisedPowersCompatible.lean#L12-L15

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoCrossPowersOfPullbackPowersStatement
import Definitions.hex_1e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfCompatibleAdicReductionsStatement
import Definitions.hex_2e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoAlgebraisedPowersCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
open GlobalTheory GlobalTheory.FormalAlg

theorem GlobalTheory.FormalAlg.cross_cancel {G : Type} [CommGroup G] (a a' g : G) (p q : ℤ) :
    (a' * g ^ q) ^ p * ((a * g ^ p) ^ q)⁻¹ = a' ^ p * (a ^ q)⁻¹ := by sorry
