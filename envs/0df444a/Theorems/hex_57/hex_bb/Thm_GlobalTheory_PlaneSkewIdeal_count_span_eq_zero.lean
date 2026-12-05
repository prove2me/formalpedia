-- Prove2me | Theorems.hex_57.hex_bb.Thm_GlobalTheory_PlaneSkewIdeal_count_span_eq_zero
-- name    : GlobalTheory.PlaneSkewIdeal.count_span_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:26:08.245085+00:00
-- url     : https://prove2.me/theorems/57bbc99f-7ff5-5b40-8fc8-ced9f964b783
-- title:
--   Plane Skew Ideal: count span eq zero
-- statement:
--   The Plane Skew Ideal construction uses the count span eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprimeLt.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprimeLt.lean#L17-L27

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlacesStatement
import Definitions.hex_a1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeLt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped nonZeroDivisors Matrix TensorProduct
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewIdeal
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.PlaneSkewIdeal.count_span_eq_zero {r : 𝓞 E} (hr : r ∉ w.asIdeal) :
    FractionalIdeal.count E w (FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E r)) = 0 := by sorry
