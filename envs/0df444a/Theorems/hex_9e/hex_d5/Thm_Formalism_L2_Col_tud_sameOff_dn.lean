-- Prove2me | Theorems.hex_9e.hex_d5.Thm_Formalism_L2_Col_tud_sameOff_dn
-- name    : Formalism.L2.Col.tud_sameOff_dn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:14:57.878958+00:00
-- url     : https://prove2.me/theorems/9ed530f2-652b-5c43-b888-2b79b745b9ba
-- title:
--   Col: tud same Off dn
-- statement:
--   The Col construction uses the tud same Off dn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnA.lean#L119-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnA.lean#L119-L129

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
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

theorem Formalism.L2.Col.tud_sameOff_dn (hc : Formalism.BasicNotions.CMData F E) (d : DecoSet E n ST SG) (P : ST) (hP : MoveHyp ST SG P)
    {g : Module.Dual (𝓞 E ⧸ P.1.asIdeal) (d.lk P)} (hg : g ≠ 0) {v : HeightOneSpectrum (𝓞 F)} (hov : IsOver v P.1) :
    Deco.SameOff ST SG v d.1 (d.dnL P g).1 := by sorry
