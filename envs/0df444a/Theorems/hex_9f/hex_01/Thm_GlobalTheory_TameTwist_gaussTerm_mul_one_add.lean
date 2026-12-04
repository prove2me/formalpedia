-- Prove2me | Theorems.hex_9f.hex_01.Thm_GlobalTheory_TameTwist_gaussTerm_mul_one_add
-- name    : GlobalTheory.TameTwist.gaussTerm_mul_one_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:27:52.844565+00:00
-- url     : https://prove2.me/theorems/9f010ab1-4edd-5e80-84bc-c2af6c5ac9fd
-- title:
--   Tame Twist: gauss Term mul one add
-- statement:
--   The Tame Twist construction uses the gauss Term mul one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean#L101-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean#L101-L110

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.TameTwist
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.TameTwist.gaussTerm_mul_one_add (χ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (c : Eˣ) {r : E} (hr : r ≠ 0) {z : E} (e : Eˣ)
    (he : (e : E) = 1 + z) :
    gaussTerm χ w c (r * (1 + z)) =
      gaussTerm χ w c r * ((((χ.locK w e)⁻¹ : ℂˣ) : ℂ) * psiAt w (algebraMap E (w.adicCompletion E) (r * z / c))) := by sorry
