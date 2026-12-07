-- Prove2me | Theorems.hex_8e.hex_36.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_mul_mem_minPar_089257045758
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_mul_mem_minPar_089257045758
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:08:16.810285+00:00
-- url     : https://prove2.me/theorems/8e365882-7ff3-57e1-8b00-ad80f27322f0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep mul mem min Par 089257045758: P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep mul mem min Par 089257045758
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep mul mem min Par 089257045758 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep mul mem min Par 089257045758 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviPartsCommute.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviPartsCommute.lean#L43-L49

import Mathlib
import Definitions.hex_8e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsKInfEqMul
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_4e.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaCompactStatement
import Definitions.hex_17.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MinimalParabolicUnipotentLeviDecompStatement
import Definitions.hex_c1.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicBlockEmbeddingCompactStatement
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_37.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EvaluationMap
import Definitions.hex_b0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviPartsCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Sep
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.KInf GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open scoped Pointwise

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_mul_mem_minPar_089257045758 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n r : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {X : Matrix (Fin n) (Fin r) E} {p q : GlobalTheory.AdelicU.GAd σ J}
    (hp : p ∈ PositivityTheory.ThKR.minPar σ J X) (hq : q ∈ PositivityTheory.ThKR.minPar σ J X) : p * q ∈ PositivityTheory.ThKR.minPar σ J X := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Sep».«mul_mem_minPar» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_mul_mem_minPar_089257045758
