-- Prove2me | Theorems.hex_91.hex_cf.Thm_GlobalTheory_LogKSDiv_GenChange_map_symPair
-- name    : GlobalTheory.LogKSDiv.GenChange.map_symPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:32:37.800206+00:00
-- url     : https://prove2.me/theorems/91cfc379-7736-5f87-a50a-320a432649ad
-- title:
--   Gen Change: map sym Pair
-- statement:
--   The Gen Change construction uses the map sym Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointLogKodairaSpencerFrameChange.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointLogKodairaSpencerFrameChange.lean#L114-L120

import Mathlib
import Definitions.hex_b5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFrameApply
import Definitions.hex_1b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerChangeOfTangentFrameStatement
import Definitions.hex_f1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulSymPairMemSpanBalancedTensorsStatement
import Definitions.hex_13.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenToFunctionFieldInjectiveAndFractionStatement
import Definitions.hex_f1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationPreservedByBaseChangeStatement
import Definitions.hex_c5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisAffineOpenRestrictBasicOpenStatement
import Definitions.hex_e9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericTangentCoefficientsUniqueAffineOpenBasisStatement
import Definitions.hex_bf.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombAtZeroSectionEigenBlockFlattenedFrameStatement
import Definitions.hex_5d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogDerivationExtensionBasicOpenStatement
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerConditionRestrictBasicOpenOfAffineStatement
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCmOrderActionMatrixOnAffineOpenStatement
import Definitions.hex_8b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointLogKodairaSpencerFrameChange
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.GenChange

theorem GlobalTheory.LogKSDiv.GenChange.map_symPair {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (e : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)) ≃ Fin n) (P : GlobalTheory.LogKSDiv.PairIx H Dw) :
    (GlobalTheory.LogKSDiv.symPair (R := R) e P).map φ = GlobalTheory.LogKSDiv.symPair (R := S) e P := by sorry
