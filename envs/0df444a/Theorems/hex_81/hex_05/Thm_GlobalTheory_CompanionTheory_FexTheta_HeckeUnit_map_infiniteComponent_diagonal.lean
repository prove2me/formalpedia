-- Prove2me | Theorems.hex_81.hex_05.Thm_GlobalTheory_CompanionTheory_FexTheta_HeckeUnit_map_infiniteComponent_diagonal
-- name    : GlobalTheory.CompanionTheory.FexTheta.HeckeUnit.map_infiniteComponent_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:11.450884+00:00
-- url     : https://prove2.me/theorems/8105cb0b-bd91-5150-b61d-6baa8c41bb5a
-- title:
--   Hecke Unit: map infinite Component diagonal
-- statement:
--   The Hecke Unit construction uses the map infinite Component diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductFormulaGlobalCharacter.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductFormulaGlobalCharacter.lean#L131-L136

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d3.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacter
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
open GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.FexTheta.HeckeUnit.map_infiniteComponent_diagonal (w : InfinitePlace K) (hw : w = Classical.arbitrary (InfinitePlace K)) (κ : Kˣ) :
    Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom
      (IdeleGroup.infiniteComponent w (IdeleGroup.toInfinite K (IdeleGroup.diagonal K κ))) = embU κ := by sorry
