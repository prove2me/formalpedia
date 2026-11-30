-- Prove2me | Theorems.hex_9b.hex_4c.Thm_GlobalTheory_LatticeCovolumeL2_polar
-- name    : GlobalTheory.LatticeCovolumeL2.polar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:28:04.870666+00:00
-- url     : https://prove2.me/theorems/9b4cc543-1967-5f41-aa7c-e41d38b20dda
-- title:
--   Lattice Covolume L2: polar
-- statement:
--   The Lattice Covolume L2 construction uses the polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormSumSmul.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormSumSmul.lean#L33-L48

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_15.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLineBasis
import Definitions.hex_d4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormSumSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.LatticeCovolumeL2

theorem GlobalTheory.LatticeCovolumeL2.polar {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian) (z w : Fin g → ℂ) :
    2 * (hermForm Hm z w).re =
      (hermForm Hm (z + w) (z + w)).re - (hermForm Hm z z).re - (hermForm Hm w w).re := by sorry
