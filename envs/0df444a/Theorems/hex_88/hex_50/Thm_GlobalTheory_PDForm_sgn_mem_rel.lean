-- Prove2me | Theorems.hex_88.hex_50.Thm_GlobalTheory_PDForm_sgn_mem_rel
-- name    : GlobalTheory.PDForm.sgn_mem_rel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:13:58.823676+00:00
-- url     : https://prove2.me/theorems/88505156-c4b2-58a9-a293-41b753dec75c
-- title:
--   PDForm: sgn mem rel
-- statement:
--   The PDForm construction uses the sgn mem rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas.lean#L85-L91

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Definitions.hex_59.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable (R : Type) [CommRing R] {B : Type} [CommRing B] [Algebra R B] {J : Ideal B} (δ : DividedPowers J)

theorem GlobalTheory.PDForm.sgn_mem_rel {x : DR R B} (hx : x ∈ rel R δ) : sgn x ∈ rel R δ := by sorry
