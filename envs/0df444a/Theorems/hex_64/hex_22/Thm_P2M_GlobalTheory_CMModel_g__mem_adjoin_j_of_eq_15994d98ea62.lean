-- Prove2me | Theorems.hex_64.hex_22.Thm_P2M_GlobalTheory_CMModel_g__mem_adjoin_j_of_eq_15994d98ea62
-- name    : P2M_GlobalTheory_CMModel_g__mem_adjoin_j_of_eq_15994d98ea62
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:24.073176+00:00
-- url     : https://prove2.me/theorems/6422a645-d5fd-549b-929b-27b200c6e07d
-- title:
--   P2 M Global Theory CMModel g  mem adjoin j of eq 15994d98ea62: P2 M Global Theory CMModel g  mem adjoin j of eq 15994d98ea62
-- statement:
--   The P2 M Global Theory CMModel g  mem adjoin j of eq 15994d98ea62 construction uses the P2 M Global Theory CMModel g  mem adjoin j of eq 15994d98ea62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSqrtNegPrimeKernelDatumOfIntegersLattice.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSqrtNegPrimeKernelDatumOfIntegersLattice.lean#L37-L54

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_5a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledPeriodPairInvariantsStatement
import Definitions.hex_b9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegersLatticeInvariantsNeZeroStatement
import Definitions.hex_eb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqrtNegPrimeKernelDatumOfIntegersLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
open GlobalTheory GlobalTheory.CMModel

theorem P2M_GlobalTheory_CMModel_g__mem_adjoin_j_of_eq_15994d98ea62 (L : PeriodPair) (h0 : L.g₂ ≠ 0) (h : L.g₃ = L.g₂) :
    L.g₂ ∈ ℚ⟮(latticeCurve L).j⟯ := by sorry

alias «GlobalTheory».«CMModel».«g₂_mem_adjoin_j_of_eq» := P2M_GlobalTheory_CMModel_g__mem_adjoin_j_of_eq_15994d98ea62
