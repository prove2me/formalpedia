-- Prove2me | Theorems.hex_6c.hex_de.Thm_GlobalTheory_CompanionTheory_SpAlg_algebraMap_degreeOneEmbedding_local
-- name    : GlobalTheory.CompanionTheory.SpAlg.algebraMap_degreeOneEmbedding_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:20.934507+00:00
-- url     : https://prove2.me/theorems/6cde061d-b529-5619-8616-a5e39e9f19ca
-- title:
--   Sp Alg: algebra Map degree One Embedding local
-- statement:
--   The Sp Alg construction uses the algebra Map degree One Embedding local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitPlaceEmbeddingProperties.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitPlaceEmbeddingProperties.lean#L46-L51

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_05.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingProperties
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpAlg
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.SpAlg.algebraMap_degreeOneEmbedding_local (v : Pl) (w : PlK K) [w.asIdeal.LiesOver v.asIdeal]
    (h : Module.finrank (Qv v) (Kv K w) = 1) (ξ : K) :
    algebraMap (Qv v) (Kv K w) (dg1 v w ξ) = algebraMap K (Kv K w) ξ := by sorry
