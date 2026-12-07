-- Prove2me | Theorems.hex_7d.hex_2b.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_diag_embed_mul_upper
-- name    : GlobalTheory.CompanionTheory.ConverseGL3NF.diag_embed_mul_upper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:22.375361+00:00
-- url     : https://prove2.me/theorems/7d2bf253-4a4a-56f7-a275-825ae9242156
-- title:
--   Converse GL3 NF: diag embed mul upper
-- statement:
--   The Converse GL3 NF construction uses the diag embed mul upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L81-L88

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3ConstantTermUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3NF
variable {K : Type} [Field K] [NumberField K]
local notation "A" => algebraMap K 𝔸[K]

theorem GlobalTheory.CompanionTheory.ConverseGL3NF.diag_embed_mul_upper (γ : GL (Fin 2) K) (u v : 𝔸[K]) :
    diaK (e1 K γ) * uni 0 u v =
      uni 0 (A (γ.val 0 0) * u + A (γ.val 0 1) * v) (A (γ.val 1 0) * u + A (γ.val 1 1) * v) * diaK (e1 K γ) := by sorry
