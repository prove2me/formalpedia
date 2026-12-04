-- Prove2me | Theorems.hex_61.hex_b9.Thm_GlobalTheory_TameTwist_locK_eq_of_levelLe
-- name    : GlobalTheory.TameTwist.locK_eq_of_levelLe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:28:20.984902+00:00
-- url     : https://prove2.me/theorems/61b98a40-a266-5989-968b-69616365ee9b
-- title:
--   Tame Twist: loc K eq of level Le
-- statement:
--   The Tame Twist construction uses the loc K eq of level Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean#L71-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean#L71-L85

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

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

theorem GlobalTheory.TameTwist.locK_eq_of_levelLe {ξ : HChar E} {w : HeightOneSpectrum (𝓞 E)} {m : ℕ} (hξ : ξ.LevelLe w m) {a b : Eˣ}
    (ha : w.valuation E (a : E) = 1) (hb : w.valuation E (b : E) = 1)
    (hd : w.valuation E ((a : E) - b) ≤ WithZero.exp (-(m : ℤ))) : ξ.locK w a = ξ.locK w b := by sorry
