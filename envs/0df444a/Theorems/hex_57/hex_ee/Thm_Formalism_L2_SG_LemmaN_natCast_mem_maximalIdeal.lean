-- Prove2me | Theorems.hex_57.hex_ee.Thm_Formalism_L2_SG_LemmaN_natCast_mem_maximalIdeal
-- name    : Formalism.L2.SG.LemmaN.natCast_mem_maximalIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:47:17.88883+00:00
-- url     : https://prove2.me/theorems/57ee6879-41fe-5147-b816-fe9a0ae8f263
-- title:
--   Lemma N: nat Cast mem maximal Ideal
-- statement:
--   The Lemma N construction uses the nat Cast mem maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/LemmaN.lean#L135-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/LemmaN.lean#L135-L156

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LemmaN
open NumberField IsDedekindDomain Ideal

theorem Formalism.L2.SG.LemmaN.natCast_mem_maximalIdeal {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
    {p : ℕ} (hp : (p : 𝓞 E) ∈ P.asIdeal) :
    ((p : ℕ) : OP E P) ∈ IsLocalRing.maximalIdeal (OP E P) := by sorry
