-- Prove2me | Theorems.hex_81.hex_51.Thm_GlobalTheory_TwU_WildChar_detAt_mid
-- name    : GlobalTheory.TwU.WildChar.detAt_mid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:54:33.713828+00:00
-- url     : https://prove2.me/theorems/8151c58e-053d-5377-9809-a03dfa7250ca
-- title:
--   Wild Char: det At mid
-- statement:
--   The Wild Char construction uses the det At mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TwistEmptyOfChartsEx.lean#L303-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TwistEmptyOfChartsEx.lean#L303-L310

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.WildChar
open _root_.Formalism.L2.Col _root_.Formalism.L2.DIV _root_.Formalism.L2.Ker _root_.Formalism.UG _root_.Formalism.L2.Forms
open NumberField IsDedekindDomain _root_.Formalism.BasicNotions _root_.Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}

theorem GlobalTheory.TwU.WildChar.detAt_mid [StarRing E] {hc : CMData F E} {ST SG Q Q' : Finset (HeightOneSpectrum (𝓞 E))} {P : HeightOneSpectrum (𝓞 E)} (hP : P ∈ Q) (hP' : P ∈ Q')
    {η : (P.adicCompletion E)ˣ →* ℂˣ} (hη : ∀ y : (P.adicCompletion E)ˣ, (∃ e : E, (y : P.adicCompletion E) = algebraMap E _ e) → η y = 1)
    {y x k : GL (Fin n) (AfE F E)} {p : DecoF E n ST SG Q} {p' : DecoF E n ST SG Q'} (h : IsPtOf hc (y * x * k) p) (h' : IsPtOf hc (y * k) p') :
    detAt F n P η x = 1 := by sorry
