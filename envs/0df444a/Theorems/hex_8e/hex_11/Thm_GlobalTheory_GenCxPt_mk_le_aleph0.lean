-- Prove2me | Theorems.hex_8e.hex_11.Thm_GlobalTheory_GenCxPt_mk_le_aleph0
-- name    : GlobalTheory.GenCxPt.mk_le_aleph0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:32:53.940458+00:00
-- url     : https://prove2.me/theorems/8e11fa55-fd4f-5781-acb5-eca6bc154d5d
-- title:
--   Gen Cx Pt: mk le aleph0
-- statement:
--   The Gen Cx Pt construction uses the mk le aleph0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComplexFramedPointOverComponentGenericPoin.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComplexFramedPointOverComponentGenericPoin.lean#L19-L23

import Mathlib
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapFgTrdeg
import Definitions.hex_a4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsAlgHomOfIsTranscendenceBasis
import Definitions.hex_c4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexFramedPointOverComponentGenericPoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open GlobalTheory.AllWt (ptF)
open GlobalTheory GlobalTheory.GenCxPt
open Cardinal

theorem GlobalTheory.GenCxPt.mk_le_aleph0 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] : #K ≤ ℵ₀ := by sorry
