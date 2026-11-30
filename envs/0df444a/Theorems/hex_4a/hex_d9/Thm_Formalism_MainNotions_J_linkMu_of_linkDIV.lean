-- Prove2me | Theorems.hex_4a.hex_d9.Thm_Formalism_MainNotions_J_linkMu_of_linkDIV
-- name    : Formalism.MainNotions.J.linkMu_of_linkDIV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:11:24.91227+00:00
-- url     : https://prove2.me/theorems/4ad95650-7970-5865-b024-8f1de5f2b84b
-- title:
--   J: link Mu of link DIV
-- statement:
--   The J construction uses the link Mu of link DIV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L775-L783
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L775-L783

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

theorem Formalism.MainNotions.J.linkMu_of_linkDIV {eps : ℝ} (Fm : FamP eps) {Cabs CH : ℝ} (h : LinkDIV Fm Cabs CH) (hN : NuFullF Fm)
    (hR : MuRank Fm) (hT : MuTu Fm) (hG : MuDGam Fm) : LinkMu Fm := by sorry
