-- Prove2me | Theorems.hex_96.hex_bf.Thm_GlobalTheory_T_memberBadPrimes_no_conjugatePair
-- name    : GlobalTheory.T.memberBadPrimes_no_conjugatePair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:37:56.370392+00:00
-- url     : https://prove2.me/theorems/96bf0020-2ef7-5a30-9683-108e91c45642
-- title:
--   T: member Bad Primes no conjugate Pair
-- statement:
--   The T construction uses the member Bad Primes no conjugate Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemberBadPrimesNoConjugatePairStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemberBadPrimesNoConjugatePairStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberBadPrimesNoConjugatePair
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_3d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberBadPrimesNoConjugatePairStatement
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory NumberField IsDedekindDomain Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.memberBadPrimes_no_conjugatePair : ∀ {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S), X.Ok → Pr.Ok → IsSel X sel → ∀ u : Pr.Word, Pr.T u ∈ S → (∀ i, Pr.g i ∈ S) → ∀ P ∈ Sall sel mu u, conjPrime₂ P ∉ Sall sel mu u := by sorry
