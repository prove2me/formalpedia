-- Prove2me | Theorems.hex_a0.hex_ba.Thm_GlobalTheory_TameTwist_psiAt_mul_congr
-- name    : GlobalTheory.TameTwist.psiAt_mul_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:28:21.507281+00:00
-- url     : https://prove2.me/theorems/a0ba73d5-dc2c-5fff-ac84-0c8ee81d30bb
-- title:
--   Tame Twist: psi At mul congr
-- statement:
--   The Tame Twist construction uses the psi At mul congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean#L112-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean#L112-L128

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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

theorem GlobalTheory.TameTwist.psiAt_mul_congr {w : HeightOneSpectrum (𝓞 E)} {c : Eˣ}
    (hc : w.valuation E (c : E) = WithZero.exp (-((2 + diffExp w : ℕ) : ℤ))) {r r' z : 𝓞 E} (h : r - r' ∈ w.asIdeal)
    (hz : z ∈ w.asIdeal) :
    psiAt w (algebraMap E (w.adicCompletion E) ((r : E) * z / c)) =
      psiAt w (algebraMap E (w.adicCompletion E) ((r' : E) * z / c)) := by sorry
