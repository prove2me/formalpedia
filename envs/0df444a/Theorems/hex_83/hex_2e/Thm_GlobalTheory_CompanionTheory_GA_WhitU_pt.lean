-- Prove2me | Theorems.hex_83.hex_2e.Thm_GlobalTheory_CompanionTheory_GA_WhitU_pt
-- name    : GlobalTheory.CompanionTheory.GA.WhitU.pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:32.732617+00:00
-- url     : https://prove2.me/theorems/832e1dcc-88eb-540c-a796-9768823b6751
-- title:
--   Whit U: pt
-- statement:
--   The Whit U construction uses the pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerExpansionUnipotent.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerExpansionUnipotent.lean#L26-L36

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_62.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerExpansionUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GA GlobalTheory.CompanionTheory.GA.WhitU

theorem GlobalTheory.CompanionTheory.GA.WhitU.pt {V : Submodule ℂ (G3 → ℂ)} (hV : WhA V) {W : G3 → ℂ} (hW : W ∈ V) (a : ℚˣ) (g : G3)
    (x : 𝔸[ℚ]) :
    W (dia (dg a 1 1) * (uni x 0 0 * g)) * (adelicChar ℚ (-x) : ℂ) =
      W (dg (idl a) 1 1 * g) * (adelicChar ℚ (algebraMap ℚ 𝔸[ℚ] ((a : ℚ) - 1) * x) : ℂ) := by sorry
