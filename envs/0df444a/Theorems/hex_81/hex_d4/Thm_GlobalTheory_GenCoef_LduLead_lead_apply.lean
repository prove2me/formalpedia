-- Prove2me | Theorems.hex_81.hex_d4.Thm_GlobalTheory_GenCoef_LduLead_lead_apply
-- name    : GlobalTheory.GenCoef.LduLead.lead_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:41:20.649105+00:00
-- url     : https://prove2.me/theorems/81d42440-5dd0-5898-a5e7-62dc87bdbcfe
-- title:
--   Ldu Lead: lead apply
-- statement:
--   The Ldu Lead construction uses the lead apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericGaussFactorisationCoeffSmulInjective.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericGaussFactorisationCoeffSmulInjective.lean#L78-L82

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_f2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGaussFactorisationCoeffSmulInjective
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
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
open GlobalTheory GlobalTheory.GenCoef GlobalTheory.GenCoef.LduLead
variable (O : Type) [CommRing O] (N : ℕ)

theorem GlobalTheory.GenCoef.LduLead.lead_apply (v w : Fin N × Fin N) :
    lead N v w = (if v = w then 1 else 0) +
      (if v.1 = v.2 then 0 else if (min v.1 v.2, min v.1 v.2) = w then 1 else 0) := by sorry
