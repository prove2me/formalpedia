-- Prove2me | Theorems.hex_ce.hex_39.Thm_GlobalTheory_WholeHT_update_ind_of_not_mem
-- name    : GlobalTheory.WholeHT.update_ind_of_not_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:58:59.075905+00:00
-- url     : https://prove2.me/theorems/ce397279-eaba-5233-a3c7-4adad9cb398b
-- title:
--   Whole HT: update ind of not mem
-- statement:
--   The Whole HT construction uses the update ind of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTatePowerSumAndSiegel.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTatePowerSumAndSiegel.lean#L37-L40

import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_83.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeTateDifferenceKilled
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVanishingDifferenceStatement
import Definitions.hex_9d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePowerSumAndSiegel
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.WholeHT
variable {Tau : Type} [Fintype Tau] {N g : ℕ} {Comp : Type} [Fintype Comp]

theorem GlobalTheory.WholeHT.update_ind_of_not_mem (S : Finset ℕ) (q : ℕ) (h : q ∉ S) : Function.update (GlobalTheory.ShFam.Pad.ArIn.ind S) q false = GlobalTheory.ShFam.Pad.ArIn.ind S := by sorry
