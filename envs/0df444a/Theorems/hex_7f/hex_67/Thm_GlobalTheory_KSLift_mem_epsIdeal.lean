-- Prove2me | Theorems.hex_7f.hex_67.Thm_GlobalTheory_KSLift_mem_epsIdeal
-- name    : GlobalTheory.KSLift.mem_epsIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:10:54.252219+00:00
-- url     : https://prove2.me/theorems/7f6732f9-5d9d-5213-b9e3-5b6248994708
-- title:
--   KSLift: mem eps Ideal
-- statement:
--   The KSLift construction uses the mem eps Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVectorFieldLiftsAffineCoverSmoothGroup.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVectorFieldLiftsAffineCoverSmoothGroup.lean#L22-L22

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_de.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomLiftOfFormallySmooth
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecVectorFieldOfDualNumberSectionStatement
import Definitions.hex_4f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldAffineOpenTransportStatement
import Definitions.hex_34.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldLiftsAffineCoverSmoothGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open GlobalTheory GlobalTheory.KSLift

theorem GlobalTheory.KSLift.mem_epsIdeal {A : Type} [CommRing A] (x : DualNumber A) : x ∈ epsIdeal A ↔ x.fst = 0 := by sorry
