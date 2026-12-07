-- Prove2me | Theorems.hex_90.hex_8b.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_order_unitCoordinate_of_integral
-- name    : GlobalTheory.CompanionTheory.FexTheta.VKMap.order_unitCoordinate_of_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:37.514932+00:00
-- url     : https://prove2.me/theorems/908b211b-e6fa-5e6b-ae2d-43246f5542cd
-- title:
--   VKMap: order unit Coordinate of integral
-- statement:
--   The VKMap construction uses the order unit Coordinate of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationVectorHomomorphism.lean#L115-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationVectorHomomorphism.lean#L115-L142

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

theorem GlobalTheory.CompanionTheory.FexTheta.VKMap.order_unitCoordinate_of_integral (hK : Module.finrank ℚ K = 2) (L : LM c v) (hL : L.ok) (κ : Kˣ) {d e : ℤ}
    (hd : IsIntegral ℤ ((d : K) * (κ : K))) (he : IsIntegral ℤ ((e : K) * ((κ⁻¹ : Kˣ) : K)))
    (hdv : Valued.v (d : Qv v) = 1) (hev : Valued.v (e : Qv v) = 1) :
    ord ((k1 L κ : (Qv v)ˣ) : Qv v) = 0 := by sorry
