-- Prove2me | Theorems.hex_60.hex_2e.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_order_unitCoordinate_field_datum
-- name    : GlobalTheory.CompanionTheory.FexTheta.VKMap.order_unitCoordinate_field_datum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:40.030071+00:00
-- url     : https://prove2.me/theorems/602e9c5f-0f55-5d1a-b2a7-92e857b1316e
-- title:
--   VKMap: order unit Coordinate field datum
-- statement:
--   The VKMap construction uses the order unit Coordinate field datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationVectorHomomorphism.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationVectorHomomorphism.lean#L108-L113

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_b2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphism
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.VKMap
variable {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} {v : Pl}

theorem GlobalTheory.CompanionTheory.FexTheta.VKMap.order_unitCoordinate_field_datum (hK : Module.finrank ℚ K = 2) (L : LM c v) (hL : L.ok) (hs : ¬ L.IsSp) (κ : Kˣ) :
    ord ((k1 L κ : (Qv v)ˣ) : Qv v) = 0 := by sorry
