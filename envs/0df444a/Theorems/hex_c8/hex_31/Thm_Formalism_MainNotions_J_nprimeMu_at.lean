-- Prove2me | Theorems.hex_c8.hex_31.Thm_Formalism_MainNotions_J_nprimeMu_at
-- name    : Formalism.MainNotions.J.nprimeMu_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:11:20.058139+00:00
-- url     : https://prove2.me/theorems/c831bd27-c540-53a4-8704-0bdccff678f2
-- title:
--   J: nprime Mu at
-- statement:
--   The J construction uses the nprime Mu at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L448-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L448-L492

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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

theorem Formalism.MainNotions.J.nprimeMu_at (D : D7) (L : SizeData₂ D) (hdef : DV.NprimeDef D L) (hZ : L.ZeroAbove)
    (hXpp : 0 ≤ L.sc.X'' D.R.n) (u : D.what₂.Word)
    (hX : ∀ v, IsUnit ((D.div.Nu u).X v).det)
    (hfg : (D.div.Nu u).L.FG) (hne : (D.div.Nu u).L ≠ ⊥) :
    |(D.div.Nu u).mu - (L.NuH u).mu - ∑ w ∈ L.supp, SizeData₂.sz w (L.sg u w)| ≤
      2 * (L.sc.X'' D.R.n * Real.log 4 + (Real.log ((D.mem u).A.T : ℝ) + (Real.log (D.host.g 0 : ℝ) +
        (Real.log (D.host.g 1 : ℝ) + (Real.log (D.host.d : ℝ) +
          Real.log ((D.mem u).C.DGam : ℝ)))))) := by sorry
