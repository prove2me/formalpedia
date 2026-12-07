-- Prove2me | Theorems.hex_b6.hex_1b.Thm_GlobalTheory_ArchDimZero_volume_univ_zero
-- name    : GlobalTheory.ArchDimZero.volume_univ_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:22:02.366947+00:00
-- url     : https://prove2.me/theorems/b61bb349-d47d-56c7-8a92-3955c53de436
-- title:
--   Arch Dim Zero: volume univ zero
-- statement:
--   The Arch Dim Zero construction uses the volume univ zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernPartSingleton.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernPartSingleton.lean#L17-L20

import Mathlib
import Definitions.hex_5c.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PairingMulFirstChern_c515752d704bb60b
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinateNearGenericPoint
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_22.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchDimZero

theorem GlobalTheory.ArchDimZero.volume_univ_zero : (volume : Measure (ReciprocityTheory.L2DbarEstimates.V 0)) Set.univ = 1 := by sorry
