-- Prove2me | Theorems.hex_ca.hex_58.Thm_GlobalTheory_CNorm_relIndex_sup_zpowers_chooseT
-- name    : GlobalTheory.CNorm.relIndex_sup_zpowers_chooseT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:55:15.177957+00:00
-- url     : https://prove2.me/theorems/ca5875ea-dfa9-57ef-8e57-8a4684f309d9
-- title:
--   CNorm: rel Index sup zpowers choose T
-- statement:
--   The CNorm construction uses the rel Index sup zpowers choose T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemPowsSUnitsChooseT.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemPowsSUnitsChooseT.lean#L12-L23

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_26.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIndependentPrimeRelIndexSubgroups
import Definitions.hex_a9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPlacePowAndNotPowStatement
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqPowMulPthPowAdicCompletionUnitStatement
import Definitions.hex_ab.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowsSubgroupOfSelfSPow
import Definitions.hex_ff.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemPowsSUnitsChooseT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.relIndex_sup_zpowers_chooseT (p : ℕ) {G : Type} [CommGroup G] (Q : Subgroup G) (d : G)
    (hp : p.Prime) (hd : d ^ p ∈ Q) (hn : d ∉ Q) :
    Q.relIndex (Q ⊔ Subgroup.zpowers d) = p := by sorry
