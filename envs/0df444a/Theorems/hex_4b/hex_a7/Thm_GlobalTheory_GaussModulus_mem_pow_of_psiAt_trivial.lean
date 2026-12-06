-- Prove2me | Theorems.hex_4b.hex_a7.Thm_GlobalTheory_GaussModulus_mem_pow_of_psiAt_trivial
-- name    : GlobalTheory.GaussModulus.mem_pow_of_psiAt_trivial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:54:56.87869+00:00
-- url     : https://prove2.me/theorems/4ba7d902-a620-5adc-a7c7-a66b2bdda6ea
-- title:
--   Gauss Modulus: mem pow of psi At trivial
-- statement:
--   The Gauss Modulus construction uses the mem pow of psi At trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemPowOfPsiAtTrivial.lean#L8-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemPowOfPsiAtTrivial.lean#L8-L45

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_ae.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKCongr
import Definitions.hex_c8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPowOfPsiAtTrivial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.GaussModulus
open GlobalTheory GlobalTheory.GaussModulus

theorem GlobalTheory.GaussModulus.mem_pow_of_psiAt_trivial {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a : ℕ) (c : Eˣ)
    (hc : w.valuation E (c : E) = WithZero.exp (-((a + diffExp w : ℕ) : ℤ))) (δ : 𝓞 E)
    (hδ : ∀ r : 𝓞 E, psiAt w (algebraMap E (w.adicCompletion E) ((δ : E) * r / c)) = 1) : δ ∈ w.asIdeal ^ a := by sorry
