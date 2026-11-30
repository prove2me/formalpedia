-- Prove2me | Theorems.hex_b4.hex_e8.Thm_Formalism_MainNotions_J_linkMu
-- name    : Formalism.MainNotions.J.linkMu
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:45:53.484156+00:00
-- url     : https://prove2.me/theorems/b4e8da1d-fa80-5739-8955-414652d7024f
-- title:
--   J: link Mu
-- statement:
--   The J construction uses the link Mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L728-L749
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L728-L749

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
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.J.linkMu {eps : ℝ} (Fm : FamP eps) (hZ : MuZero Fm) (hF : MuFG Fm) (hR : MuRank Fm)
    (hT : MuTu Fm) (hG : MuDGam Fm) : LinkMu Fm := by sorry
