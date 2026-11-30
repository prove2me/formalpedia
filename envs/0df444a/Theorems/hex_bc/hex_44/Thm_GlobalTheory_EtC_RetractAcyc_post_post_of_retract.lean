-- Prove2me | Theorems.hex_bc.hex_44.Thm_GlobalTheory_EtC_RetractAcyc_post_post_of_retract
-- name    : GlobalTheory.EtC.RetractAcyc.post_post_of_retract
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:22.45345+00:00
-- url     : https://prove2.me/theorems/bc440c5e-1042-508b-91f1-b361f44d4ab7
-- title:
--   Retract Acyc: post post of retract
-- statement:
--   The Retract Acyc construction uses the post post of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonEtaleHypercohomologyOfRetract.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonEtaleHypercohomologyOfRetract.lean#L20-L31

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_33.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonEtaleHypercohomologyOfRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RetractAcyc

theorem GlobalTheory.EtC.RetractAcyc.post_post_of_retract (R : Type) [CommRing R] {M M' : Shv R} (i : M ⟶ M') (r : M' ⟶ M) (h : i ≫ r = 𝟙 M)
    (K : Cx R) (n : ℤ) (x : HK R K M n) : HK.post R K r n (HK.post R K i n x) = x := by sorry
