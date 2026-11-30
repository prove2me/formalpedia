-- Prove2me | Theorems.hex_ae.hex_84.Thm_Formalism_MainNotions_J_sum_lwP_le_primes
-- name    : Formalism.MainNotions.J.sum_lwP_le_primes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:13:47.80413+00:00
-- url     : https://prove2.me/theorems/ae84ed9b-84ce-5f14-ba91-ec2c8c746487
-- title:
--   J: sum lw P le primes
-- statement:
--   The J construction uses the sum lw P le primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L303-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L303-L314

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN

theorem Formalism.MainNotions.J.sum_lwP_le_primes (D : D7) (S : Finset D.what₂.places.Pl) (P : Finset ℕ)
    (h : ∀ w ∈ S, D.what₂.places.resChar w ∈ P) :
    ∑ w ∈ S, SizeData₂.lwP w ≤ ∑ p ∈ P, Real.log p := by sorry
