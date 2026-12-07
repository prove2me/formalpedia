-- Prove2me | Theorems.hex_66.hex_d9.Thm_GlobalTheory_CompanionTheory_RSZeta_Ed_eq
-- name    : GlobalTheory.CompanionTheory.RSZeta.Ed_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:33.563125+00:00
-- url     : https://prove2.me/theorems/66d9174f-1c5f-5285-9676-7fad42495d26
-- title:
--   RSZeta: Ed eq
-- statement:
--   The RSZeta construction uses the Ed eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralConvergence.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralConvergence.lean#L58-L68

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_67.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiablePartialZetaIntegralStatement
import Definitions.hex_45.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableBoundaryZetaTermStatement
import Definitions.hex_a7.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrandStatement
import Definitions.hex_56.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerZetaIntegralBoundaryRelationStatement
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryZetaTermFunctionalEquationStatement
import Definitions.hex_0d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralFunctionalEquationStatement
import Definitions.hex_40.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta

theorem GlobalTheory.CompanionTheory.RSZeta.Ed_eq {μ : Measure G2} {𝓕 : Set G2} {H : G2 → ℂ} {c : HeckeCharacter ℚ} {Φ Φ' : (Fin 2 → 𝔸[ℚ]) → ℂ} {s : ℂ}
    (hs : 1 < s.re)
    (hz : Zg μ 𝓕 H c Φ s = Zp μ 𝓕 H c Φ s + Zp μ 𝓕 H c⁻¹ Φ' (1 - s) + Φ' 0 * Jl μ 𝓕 H c (s - 1) - Φ 0 * Jl μ 𝓕 H c s)
    (h0 : Jl μ 𝓕 H c s * (1 - 2 ^ (-s)) = Bd μ 𝓕 H c s * 2 ^ (-s))
    (h1 : Jl μ 𝓕 H c (s - 1) * (1 - 2 ^ (-(s - 1))) = Bd μ 𝓕 H c (s - 1) * 2 ^ (-(s - 1))) :
    Ed μ 𝓕 H c Φ Φ' s = (1 - 2 ^ (1 - s)) * Zg μ 𝓕 H c Φ s := by sorry
