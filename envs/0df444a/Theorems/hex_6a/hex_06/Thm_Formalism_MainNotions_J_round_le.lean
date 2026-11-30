-- Prove2me | Theorems.hex_6a.hex_06.Thm_Formalism_MainNotions_J_round_le
-- name    : Formalism.MainNotions.J.round_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:29.222034+00:00
-- url     : https://prove2.me/theorems/6a06148b-6f05-5fc3-a502-8a5e80394774
-- title:
--   J: round le
-- statement:
--   The J construction uses the round le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L401-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L401-L429

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
open Classical

theorem Formalism.MainNotions.J.round_le (D : D7) (L : SizeData₂ D) (hdef : DV.NprimeDef D L) (u : D.what₂.Word)
    (hX : ∀ v, IsUnit ((D.div.Nu u).X v).det)
    (hfg : (D.div.Nu u).L.FG) (hne : (D.div.Nu u).L ≠ ⊥) :
    |(D.div.Nu u).mu - (L.NuH u).mu - ∑ w ∈ L.supp, SizeData₂.sz w (L.sg u w)| ≤
      2 * ∑ w ∈ L.supp.filter (fun w => L.sg u w ≠ 0), SizeData₂.lwP w := by sorry
