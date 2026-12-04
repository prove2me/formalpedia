-- Prove2me | Theorems.hex_4f.hex_86.Thm_GlobalTheory_ProperCurve_krullDim_eq
-- name    : GlobalTheory.ProperCurve.krullDim_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:27:01.189408+00:00
-- url     : https://prove2.me/theorems/4f8642b8-ee9e-5c8f-9f54-2cb9b716456b
-- title:
--   Proper Curve: krull Dim eq
-- statement:
--   The Proper Curve construction uses the krull Dim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalSubringGenericPoint.lean#L205-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalSubringGenericPoint.lean#L205-L206

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
open GlobalTheory.ExtendLineBundle GlobalTheory.ProjSpace
variable {C : Scheme.{0}} [IsIntegral C]
attribute [local instance] GlobalTheory.ProperCurve.specOrder
omit [IsIntegral C]

theorem GlobalTheory.ProperCurve.krullDim_eq : Order.krullDim C = topologicalKrullDim C := by sorry
