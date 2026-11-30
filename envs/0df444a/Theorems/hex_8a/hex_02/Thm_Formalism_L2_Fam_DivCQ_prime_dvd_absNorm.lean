-- Prove2me | Theorems.hex_8a.hex_02.Thm_Formalism_L2_Fam_DivCQ_prime_dvd_absNorm
-- name    : Formalism.L2.Fam.DivCQ.prime_dvd_absNorm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:44:29.712492+00:00
-- url     : https://prove2.me/theorems/8a02c903-291b-5d9c-a646-a8493e6a9b73
-- title:
--   Div CQ: prime dvd abs Norm
-- statement:
--   The Div CQ construction uses the prime dvd abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L134-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L134-L147

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem Formalism.L2.Fam.DivCQ.prime_dvd_absNorm {p : ℕ} (hp : p.Prime) {P : HeightOneSpectrum (𝓞 D.host.E)} (h : ((p : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal) :
    p ∣ Ideal.absNorm P.asIdeal := by sorry
