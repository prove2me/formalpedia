-- Prove2me | Theorems.hex_97.hex_22.Thm_PositivityTheory_Xgn_A_s_pullback_joinCoords_eq_joinCoord
-- name    : PositivityTheory.Xgn.A_s_pullback.joinCoords_eq_joinCoord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T01:42:35.494166+00:00
-- url     : https://prove2.me/theorems/97223054-4323-5ae5-bb08-b4100af1b3ef
-- title:
--   A s pullback: join Coords eq join Coord
-- statement:
--   The A s pullback construction uses the join Coords eq join Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XSPullback.lean#L227-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XSPullback.lean#L227-L230

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorJoinPullback
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_3d.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PComponentDim
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_0c.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PConeTrdegFnField
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin
import Definitions.hex_50.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiProjectivePrimeIntersectionStatement
import Definitions.hex_0a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FieldExtensionIntersectionInvarianceStatement
import Definitions.hex_28.hex_ea.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mcIdeal joinCoord bcCoord pullDeg liftVar fnField modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_s_pullback
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω]
  [Algebra O Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {K' : Type} [Fintype K'] [DecidableEq K'] {ι' : K' → Type}
omit [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']

theorem PositivityTheory.Xgn.A_s_pullback.joinCoords_eq_joinCoord (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω) :
    joinCoords y y' = joinCoord y y' := by sorry
