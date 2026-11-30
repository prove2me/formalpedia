-- Prove2me | Theorems.hex_9c.hex_3f.Thm_P2M_GlobalTheory_EtC_ofArrows_sigma__mem_etale_82b742820754
-- name    : P2M_GlobalTheory_EtC_ofArrows_sigma__mem_etale_82b742820754
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:03.917182+00:00
-- url     : https://prove2.me/theorems/9c3f6945-68c3-51fa-b32d-8729bd80770b
-- title:
--   P2 M Global Theory Et C of Arrows sigma  mem etale 82b742820754: P2 M Global Theory Et C of Arrows sigma  mem etale 82b742820754
-- statement:
--   The P2 M Global Theory Et C of Arrows sigma  mem etale 82b742820754 construction uses the P2 M Global Theory Et C of Arrows sigma  mem etale 82b742820754 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecSigmaBijective.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecSigmaBijective.lean#L7-L11

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecSigmaBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem P2M_GlobalTheory_EtC_ofArrows_sigma__mem_etale_82b742820754 {ι : Type} (V : ι → Scheme.{0}) :
    Presieve.ofArrows V (Sigma.ι V) ∈ Scheme.etalePrecoverage (∐ V) := by sorry

alias «GlobalTheory».«EtC».«ofArrows_sigmaι_mem_etale» := P2M_GlobalTheory_EtC_ofArrows_sigma__mem_etale_82b742820754
