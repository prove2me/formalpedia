-- Prove2me | Theorems.hex_7f.hex_77.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PartialLFunctionCharacter_IsPartialL_eq_lPartial
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter.IsPartialL.eq_lPartial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:36.845378+00:00
-- url     : https://prove2.me/theorems/7f775ccd-4bc9-5fb4-aa4b-96ab7f002ed8
-- title:
--   Is Partial L: eq l Partial
-- statement:
--   The Is Partial L construction uses the eq l Partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PartialLFunctionCharacter.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PartialLFunctionCharacter.lean#L34-L35

import Mathlib
import Definitions.hex_c0.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NotRootUnity
import Definitions.hex_e2.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PartialLFunctionCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter.IsPartialL.eq_lPartial {S : Finset (HeightOneSpectrum (𝓞 D.host.F))} {χ : (AE D)ˣ →* Circle} {Λ : ℂ → ℂ}
    (h : IsPartialL S χ Λ) {s : ℂ} (hs : 1 < s.re) : Λ s = lPartial S χ s := by sorry
