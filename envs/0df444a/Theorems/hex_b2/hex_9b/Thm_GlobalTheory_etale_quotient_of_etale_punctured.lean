-- Prove2me | Theorems.hex_b2.hex_9b.Thm_GlobalTheory_etale_quotient_of_etale_punctured
-- name    : GlobalTheory.etale_quotient_of_etale_punctured
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:49.991904+00:00
-- url     : https://prove2.me/theorems/b29bd287-24aa-4ebb-9d04-079cabfaedba
-- title:
--   Global Theory: etale quotient of etale punctured
-- statement:
--   The Global Theory construction uses the etale quotient of etale punctured property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleQuotientOfEtalePunctured.lean#L8-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleQuotientOfEtalePunctured.lean#L8-L53

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_1e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleQuotientOfEtalePunctured
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.etale_quotient_of_etale_punctured :
    ∀ (R A : Type) [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A] (f : R)
      [IsLocalRing (R ⧸ Ideal.span {f})],
      (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R →
        Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) →
      ∀ (P : Ideal (R ⧸ Ideal.span {f})) [P.IsPrime], P ≠ maximalIdeal (R ⧸ Ideal.span {f}) →
        Algebra.Etale (Localization.AtPrime P)
          (TensorProduct (R ⧸ Ideal.span {f}) (Localization.AtPrime P)
            (A ⧸ (Ideal.span {f}).map (algebraMap R A))) := by sorry
