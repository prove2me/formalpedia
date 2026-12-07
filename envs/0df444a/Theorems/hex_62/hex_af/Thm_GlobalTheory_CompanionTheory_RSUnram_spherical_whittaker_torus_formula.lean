-- Prove2me | Theorems.hex_62.hex_af.Thm_GlobalTheory_CompanionTheory_RSUnram_spherical_whittaker_torus_formula
-- name    : GlobalTheory.CompanionTheory.RSUnram.spherical_whittaker_torus_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:10.435879+00:00
-- url     : https://prove2.me/theorems/62af4e4c-83a6-58af-ac6f-38f28ba78104
-- title:
--   RSUnram: spherical whittaker torus formula
-- statement:
--   The RSUnram construction uses the spherical whittaker torus formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedRankinSelbergLocalFactor.lean#L237-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedRankinSelbergLocalFactor.lean#L237-L257

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d2.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedCharacterEquivariance
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
import Definitions.hex_32.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedGaugeEstimate
import Definitions.hex_30.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeEsymmLMulSchur
import Definitions.hex_50.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnram
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RSUnram.spherical_whittaker_torus_formula {ψ₀ : AddChar F ℂ} (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1) (z : Fin 2 → ℂˣ) (a : Fˣ) :
    sphericalWhittaker ψ₀ z (Ad3.dg2 a 1) =
      if 0 ≤ ord (a : F) then sqrtQ F ^ (-ord (a : F)) * hs (z 0) (z 1) (ord (a : F)).toNat else 0 := by sorry
