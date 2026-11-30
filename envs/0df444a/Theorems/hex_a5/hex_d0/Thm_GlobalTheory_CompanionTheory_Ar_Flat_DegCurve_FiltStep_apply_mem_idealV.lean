-- Prove2me | Theorems.hex_a5.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_apply_mem_idealV
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep.apply_mem_idealV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:17:28.44928+00:00
-- url     : https://prove2.me/theorems/a5d0e7ab-d25b-5864-9680-16623dd20df8
-- title:
--   Filt Step: apply mem ideal V
-- statement:
--   The Filt Step construction uses the apply mem ideal V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlgebraActionBundleFiltrationStep.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlgebraActionBundleFiltrationStep.lean#L16-L18

import Mathlib
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_f6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Flat.DegCurve GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
variable {K A V : Type} [Field K] [CommRing A] [AddCommGroup V] [Module K V]

theorem GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep.apply_mem_idealV (τ : A →+* Module.End K V) {J : Ideal A} {a : A} (ha : a ∈ J) (v : V) :
    τ a v ∈ idealV τ J := by sorry
