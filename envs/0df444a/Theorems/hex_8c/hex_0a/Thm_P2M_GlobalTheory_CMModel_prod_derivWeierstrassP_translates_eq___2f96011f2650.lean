-- Prove2me | Theorems.hex_8c.hex_0a.Thm_P2M_GlobalTheory_CMModel_prod_derivWeierstrassP_translates_eq___2f96011f2650
-- name    : P2M_GlobalTheory_CMModel_prod_derivWeierstrassP_translates_eq___2f96011f2650
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:08.213466+00:00
-- url     : https://prove2.me/theorems/8c0a5b39-b256-5da9-8e38-af81097c7454
-- title:
--   P2 M Global Theory CMModel prod deriv Weierstrass P translates eq   2f96011f2650: P2 M Global Theory CMModel prod deriv Weierstrass P translates eq   2f96011f2650
-- statement:
--   The P2 M Global Theory CMModel prod deriv Weierstrass P translates eq   2f96011f2650 construction uses the P2 M Global Theory CMModel prod deriv Weierstrass P translates eq   2f96011f2650 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductDerivWeierstrassPHalfPeriodsDiscriminant.lean#L13-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductDerivWeierstrassPHalfPeriodsDiscriminant.lean#L13-L75

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicThreeRootsStatement
import Definitions.hex_72.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivWeierstrassPAddHalfPeriodStatement
import Definitions.hex_98.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDerivWeierstrassPHalfPeriodsDiscriminant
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

theorem P2M_GlobalTheory_CMModel_prod_derivWeierstrassP_translates_eq___2f96011f2650 : ∀ (L : PeriodPair) (a b t : ℂ),
    a ∉ L.lattice → b ∉ L.lattice → a + b ∉ L.lattice → 2 * a ∈ L.lattice →
    2 * b ∈ L.lattice → 2 * t ∉ L.lattice →
    L.derivWeierstrassP t * L.derivWeierstrassP (t + a) * L.derivWeierstrassP (t + b) *
      L.derivWeierstrassP (t + (a + b)) = (latticeCurve L).Δ := by sorry

alias «GlobalTheory».«CMModel».«prod_derivWeierstrassP_translates_eq_Δ» := P2M_GlobalTheory_CMModel_prod_derivWeierstrassP_translates_eq___2f96011f2650
