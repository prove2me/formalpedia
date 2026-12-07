-- Prove2me | Theorems.hex_91.hex_59.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_term_Y
-- name    : GlobalTheory.CompanionTheory.ConverseGL3NF.term_Y
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:22.064698+00:00
-- url     : https://prove2.me/theorems/9159231c-cfcd-56f5-88a4-ddf1bd45e52a
-- title:
--   Converse GL3 NF: term Y
-- statement:
--   The Converse GL3 NF construction uses the term Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L127-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L127-L141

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

theorem GlobalTheory.CompanionTheory.ConverseGL3NF.term_Y {W : G3K K → ℂ} (hpsi : ∀ x y z g, W (uni x y z * g) = (adelicChar K (x + z) : ℂ) * W g)
    (γ : GL (Fin 2) K) (g : G3K K) :
    ∫ y in vecDomain K (Fin 2), W (diaK (e1 K γ) * (uni 0 (y 0) (y 1) * g)) ∂vecMeasure K (Fin 2) = 0 := by sorry
