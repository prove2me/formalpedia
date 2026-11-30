-- Prove2me | Theorems.hex_75.hex_50.Thm_GlobalTheory_EtC_ProdCoh_bij_of_eq
-- name    : GlobalTheory.EtC.ProdCoh.bij_of_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:38:36.9183+00:00
-- url     : https://prove2.me/theorems/7550780f-377b-5c6b-845f-0ec7567f0b27
-- title:
--   Prod Coh: bij of eq
-- statement:
--   The Prod Coh construction uses the bij of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyProdRingProjectionsBijective.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyProdRingProjectionsBijective.lean#L18-L20

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_55.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBiprodInlInrBijective
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSpecProdBijectiveStatement
import Definitions.hex_8f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafBiprodDescIsIsoOfResBijectiveStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChainsDiscBiprodDescIsIsoStatement
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ProdCoh

theorem GlobalTheory.EtC.ProdCoh.bij_of_eq {α β : Sort*} {f g : α → β} (h : ∀ x, f x = g x) (hg : Function.Bijective g) :
    Function.Bijective f := by sorry
