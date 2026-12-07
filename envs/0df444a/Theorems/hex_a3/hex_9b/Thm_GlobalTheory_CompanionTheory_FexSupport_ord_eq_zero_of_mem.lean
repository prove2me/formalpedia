-- Prove2me | Theorems.hex_a3.hex_9b.Thm_GlobalTheory_CompanionTheory_FexSupport_ord_eq_zero_of_mem
-- name    : GlobalTheory.CompanionTheory.FexSupport.ord_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:56:12.373519+00:00
-- url     : https://prove2.me/theorems/a39bd849-f00e-5744-8f77-84d3e79950dd
-- title:
--   Fex Support: ord eq zero of mem
-- statement:
--   The Fex Support construction uses the ord eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCoefficientVanishesAtLargeOrder.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCoefficientVanishesAtLargeOrder.lean#L29-L34

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_11.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegral
import Definitions.hex_cc.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCoefficientVanishesAtLargeOrder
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexSupport
open ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.FexSupport.ord_eq_zero_of_mem {u : Fˣ} (h₁ : (u : F) ∈ 𝒪[F]) (h₂ : ((u⁻¹ : Fˣ) : F) ∈ 𝒪[F]) :
    ord (u : F) = 0 := by sorry
