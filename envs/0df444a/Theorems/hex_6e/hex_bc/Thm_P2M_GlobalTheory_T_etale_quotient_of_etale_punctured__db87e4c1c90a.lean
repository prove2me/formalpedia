-- Prove2me | Theorems.hex_6e.hex_bc.Thm_P2M_GlobalTheory_T_etale_quotient_of_etale_punctured__db87e4c1c90a
-- name    : P2M_GlobalTheory_T_etale_quotient_of_etale_punctured__db87e4c1c90a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:23.26866+00:00
-- url     : https://prove2.me/theorems/6ebc5f4c-dd7d-5409-b0cb-0ca310f2b001
-- title:
--   P2 M Global Theory T etale quotient of etale punctured  db87e4c1c90a: P2 M Global Theory T etale quotient of etale punctured  db87e4c1c90a
-- statement:
--   The P2 M Global Theory T etale quotient of etale punctured  db87e4c1c90a construction uses the P2 M Global Theory T etale quotient of etale punctured  db87e4c1c90a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleQuotientOfEtalePuncturedStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleQuotientOfEtalePuncturedStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleQuotientOfEtalePunctured
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_eb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleQuotientOfEtalePuncturedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_etale_quotient_of_etale_punctured__db87e4c1c90a : ∀ (R A : Type) [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A] (f : R) [IsLocalRing (R ⧸ Ideal.span {f})], (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → ∀ (P : Ideal (R ⧸ Ideal.span {f})) [P.IsPrime], P ≠ maximalIdeal (R ⧸ Ideal.span {f}) → Algebra.Etale (Localization.AtPrime P) (TensorProduct (R ⧸ Ideal.span {f}) (Localization.AtPrime P) (A ⧸ (Ideal.span {f}).map (algebraMap R A))) := by sorry

alias «GlobalTheory».«T».«etale_quotient_of_etale_punctured'» := P2M_GlobalTheory_T_etale_quotient_of_etale_punctured__db87e4c1c90a
