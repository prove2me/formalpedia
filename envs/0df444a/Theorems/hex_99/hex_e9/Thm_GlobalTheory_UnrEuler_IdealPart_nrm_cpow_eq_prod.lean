-- Prove2me | Theorems.hex_99.hex_e9.Thm_GlobalTheory_UnrEuler_IdealPart_nrm_cpow_eq_prod
-- name    : GlobalTheory.UnrEuler.IdealPart.nrm_cpow_eq_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:44.147919+00:00
-- url     : https://prove2.me/theorems/99e9516a-da03-531b-9d37-81d04d78f630
-- title:
--   Ideal Part: nrm cpow eq prod
-- statement:
--   The Ideal Part construction uses the nrm cpow eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateGroupPointsInjectiveMul.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateGroupPointsInjectiveMul.lean#L30-L43

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.IdealPart

theorem GlobalTheory.UnrEuler.IdealPart.nrm_cpow_eq_prod {E : Type} [Field E] [NumberField E] {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h : 𝔞 ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : ∀ w, FractionalIdeal.count E w 𝔞 ≠ 0 → w ∈ S) (s : ℂ) :
    (nrm 𝔞 : ℂ) ^ (-s) = ∏ w ∈ S, npow w (-(s * (FractionalIdeal.count E w 𝔞 : ℂ))) := by sorry
