-- Prove2me | Theorems.hex_6c.hex_45.Thm_LateralTheory_EtaleFoundations_AwExPf_ev_ext
-- name    : LateralTheory.EtaleFoundations.AwExPf.ev_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:41.884134+00:00
-- url     : https://prove2.me/theorems/6c4592d4-a4d4-495a-8a32-4256614470a2
-- title:
--   Aw Ex Pf: ev ext
-- statement:
--   The Aw Ex Pf construction uses the ev ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/FreeExt.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/FreeExt.lean#L28-L39

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e4.hex_28.Def_Development_EtaleCohomology_TateTwists_AlexanderWhitneyExistence
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_be.hex_7f.Def_Development_EtaleCohomology_TateTwists_FreeExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AwExPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.AwExPf.ev_ext {E : Spc} {I : Cx R} {n : ℤ} (α β : Cochain ((chains R).obj E) I n)
    (h : ∀ p s h U x, ev α p s h U x = ev β p s h U x) : α = β := by sorry
