-- Prove2me | Theorems.hex_49.hex_97.Thm_LateralTheory_EtaleFoundations_AwExPf_ev_add
-- name    : LateralTheory.EtaleFoundations.AwExPf.ev_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:28.885305+00:00
-- url     : https://prove2.me/theorems/4997c63d-612b-5ec3-9b0f-129299c73b38
-- title:
--   Aw Ex Pf: ev add
-- statement:
--   The Aw Ex Pf construction uses the ev add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/FreeExt.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/FreeExt.lean#L12-L16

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

theorem LateralTheory.EtaleFoundations.AwExPf.ev_add {E : Spc} {I : Cx R} {n : ℤ} (α β : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (α + β) p s h U x = ev α p s h U x + ev β p s h U x := by sorry
