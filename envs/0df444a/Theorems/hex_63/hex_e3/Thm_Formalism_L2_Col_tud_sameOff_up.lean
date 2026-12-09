-- Prove2me | Theorems.hex_63.hex_e3.Thm_Formalism_L2_Col_tud_sameOff_up
-- name    : Formalism.L2.Col.tud_sameOff_up
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:13:52.325384+00:00
-- url     : https://prove2.me/theorems/63e3a98c-8ec1-5381-982d-6f44294f661f
-- title:
--   Col: tud same Off up
-- statement:
--   The Col construction uses the tud same Off up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnA.lean#L109-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnA.lean#L109-L117

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.tud_sameOff_up (hc : Formalism.BasicNotions.CMData F E) (d : DecoSet E n ST SG) (P : ST) (hP : MoveHyp ST SG P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) {v : HeightOneSpectrum (𝓞 F)} (hov : IsOver v P.1) {r : Sp E n}
    (hr : r ∈ d.1.N) (hfr : d.1.f P r = 1) : Deco.SameOff ST SG v d.1 (d.up P q r).1 := by sorry
