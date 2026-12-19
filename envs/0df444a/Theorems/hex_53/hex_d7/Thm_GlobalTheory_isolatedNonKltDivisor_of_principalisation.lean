-- Prove2me | Theorems.hex_53.hex_d7.Thm_GlobalTheory_isolatedNonKltDivisor_of_principalisation
-- name    : GlobalTheory.isolatedNonKltDivisor_of_principalisation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T03:27:56.658153+00:00
-- url     : https://prove2.me/theorems/53d74cf4-ba15-5ea4-bb67-4bfbb3d777f7
-- title:
--   Global Theory: isolated Non Klt Divisor of principalisation
-- statement:
--   The Global Theory construction uses the isolated Non Klt Divisor of principalisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolatedNonKltDivisorOfPrincipalisation.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolatedNonKltDivisorOfPrincipalisation.lean#L17-L26

import Mathlib
import Definitions.hex_f4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCanonicalCutAngehrnSiuInductionStatement
import Definitions.hex_9e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsolatedLcCentreOfZeroLcThresholdStatement
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_35.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolatedNonKltDivisorOfPrincipalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep GlobalTheory.FieldPair
open GlobalTheory

theorem GlobalTheory.isolatedNonKltDivisor_of_principalisation :
    GlobalTheory.Published.Principalisation → GlobalTheory.Published.IsolatedNonKltDivisor := by sorry
