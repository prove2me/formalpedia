-- Prove2me | Theorems.hex_6b.hex_a5.Thm_LateralTheory_EtaleFoundations_EvB_ev_compHom
-- name    : LateralTheory.EtaleFoundations.EvB.ev_compHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:16.479577+00:00
-- url     : https://prove2.me/theorems/6ba51cff-d010-58bf-9463-b884bee43020
-- title:
--   Ev B: ev comp Hom
-- statement:
--   The Ev B construction uses the ev comp Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainCochainEvalBasicPropertiesHold.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainCochainEvalBasicPropertiesHold.lean#L17-L19

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a5.hex_4e.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationLinear
import Definitions.hex_c3.hex_4d.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalBasicPropertiesHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvB
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.EvB.ev_compHom {E : Spc} {I J : Cx R} {n : ℤ} (m : I ⟶ J) (α : Cochain ((chains R).obj E) I n) p s h U x :
    ev (α.comp (Cochain.ofHom m) (add_zero n)) p s h U x = Sec.map (m.f s) (ev α p s h U x) := by sorry
