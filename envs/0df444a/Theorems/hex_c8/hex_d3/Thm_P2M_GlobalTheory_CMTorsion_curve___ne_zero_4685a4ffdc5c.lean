-- Prove2me | Theorems.hex_c8.hex_d3.Thm_P2M_GlobalTheory_CMTorsion_curve___ne_zero_4685a4ffdc5c
-- name    : P2M_GlobalTheory_CMTorsion_curve___ne_zero_4685a4ffdc5c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:05:53.601177+00:00
-- url     : https://prove2.me/theorems/c8d3970c-7560-5286-a301-5d3490b2e243
-- title:
--   P2 M Global Theory CMTorsion curve   ne zero 4685a4ffdc5c: P2 M Global Theory CMTorsion curve   ne zero 4685a4ffdc5c
-- statement:
--   The P2 M Global Theory CMTorsion curve   ne zero 4685a4ffdc5c construction uses the P2 M Global Theory CMTorsion curve   ne zero 4685a4ffdc5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicMapToProjectiveSpace.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicMapToProjectiveSpace.lean#L77-L86

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_23.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnimodularSolCoords
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapTangentDifferential
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingStalk
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMapToProjectiveSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory.CMTorsion
open GlobalTheory.WeierstrassCurve (scheme toSpec mapHom)
open GlobalTheory GlobalTheory.CMTorsion
open Filter Topology GlobalTheory.ProjHol

theorem P2M_GlobalTheory_CMTorsion_curve___ne_zero_4685a4ffdc5c (Λ : PeriodPair) (Ω : ℂ) (hΩ : Ω ≠ 0) : (curve Λ Ω).Δ ≠ 0 := by sorry

alias «GlobalTheory».«CMTorsion».«curve_Δ_ne_zero» := P2M_GlobalTheory_CMTorsion_curve___ne_zero_4685a4ffdc5c
