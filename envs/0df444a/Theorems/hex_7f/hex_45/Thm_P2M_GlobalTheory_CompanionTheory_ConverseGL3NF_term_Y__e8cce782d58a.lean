-- Prove2me | Theorems.hex_7f.hex_45.Thm_P2M_GlobalTheory_CompanionTheory_ConverseGL3NF_term_Y__e8cce782d58a
-- name    : P2M_GlobalTheory_CompanionTheory_ConverseGL3NF_term_Y__e8cce782d58a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:08.142107+00:00
-- url     : https://prove2.me/theorems/7f459b5e-c835-564a-9b08-32d25b87c6e0
-- title:
--   P2 M Global Theory Companion Theory Converse GL3 NF term Y  e8cce782d58a: P2 M Global Theory Companion Theory Converse GL3 NF term Y  e8cce782d58a
-- statement:
--   The P2 M Global Theory Companion Theory Converse GL3 NF term Y  e8cce782d58a construction uses the P2 M Global Theory Companion Theory Converse GL3 NF term Y  e8cce782d58a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L151-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L151-L187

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

theorem P2M_GlobalTheory_CompanionTheory_ConverseGL3NF_term_Y__e8cce782d58a {W : G3K K → ℂ} (hc : Continuous W)
    (hpsi : ∀ x y z g, W (uni x y z * g) = (adelicChar K (x + z) : ℂ) * W g)
    (γ : GL (Fin 2) K) (g : G3K K) :
    ∫ y in vecDomain K (Fin 2), W (diaK (e1 K γ) * (lowM (y 0) * uni 0 0 (y 1) * g))
      ∂vecMeasure K (Fin 2) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«ConverseGL3NF».«term_Y'» := P2M_GlobalTheory_CompanionTheory_ConverseGL3NF_term_Y__e8cce782d58a
