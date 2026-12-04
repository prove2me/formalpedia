-- Prove2me | Theorems.hex_87.hex_02.Thm_GlobalTheory_Hk3_MinuscTopLocal_unif_ne_zero
-- name    : GlobalTheory.Hk3.MinuscTopLocal.unif_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:47.279167+00:00
-- url     : https://prove2.me/theorems/87021ccf-9102-5ece-b270-91e4f5589f75
-- title:
--   Minusc Top Local: unif ne zero
-- statement:
--   The Minusc Top Local construction uses the unif ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CartanExponentsNonnegMinusculeTopProduct.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CartanExponentsNonnegMinusculeTopProduct.lean#L49-L53

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTerm
import Definitions.hex_0e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CartanExponentsNonnegMinusculeTopProduct
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.MinuscTopLocal

theorem GlobalTheory.Hk3.MinuscTopLocal.unif_ne_zero {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : v.adicCompletion F} (hϖ : Formalism.UG.IsUnifV F v ϖ) : ϖ ≠ 0 := by sorry
