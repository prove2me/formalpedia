-- Prove2me | Theorems.hex_75.hex_9f.Thm_GlobalTheory_WeylLatDualPf_expand_prod
-- name    : GlobalTheory.WeylLatDualPf.expand_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:53.765479+00:00
-- url     : https://prove2.me/theorems/759fdcd5-1e10-51e4-a76d-bb5a93747502
-- title:
--   Weyl Lat Dual Pf: expand prod
-- statement:
--   The Weyl Lat Dual Pf construction uses the expand prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylLatticeDualityPadicMinors.lean#L159-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylLatticeDualityPadicMinors.lean#L159-L170

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_f7.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramInjectivity_InstFintypeColChoice
import Definitions.hex_01.hex_79.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwCauchyBinet
import Definitions.hex_c4.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwInjective
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_79.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnMinorProductsFockReproducingDualWeylStatement
import Definitions.hex_29.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnProductTransitionMatricesStatement
import Definitions.hex_1b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeIntegralColumnMinorExpansionStatement
import Definitions.hex_c2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFockFunctionalOnNablaXProductsStatement
import Definitions.hex_cf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualityPadicMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
attribute [local instance 2000] RelEmbedding.instFintype
noncomputable section
open GlobalTheory GlobalTheory.WeylLatDualPf

theorem GlobalTheory.WeylLatDualPf.expand_prod (p : ℕ) [Fact p.Prime] {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N : ℕ) {κ κ' : Lt → Type}
    [∀ s, Fintype (κ s)] [∀ s, Fintype (κ' s)] (u : ∀ s, κ s → MvPolynomial (Fin N × Fin N) ℤ)
    (v : ∀ s, κ' s → MvPolynomial (Fin N × Fin N) ℤ) (M : ∀ s, κ s → κ' s → ℤ)
    (h : ∀ s j, u s j = ∑ k, M s j k • v s k) (i : ∀ s, κ s) :
    ∏ s, rho p N s (u s (i s)) = ∑ k : (∀ s, κ' s), C (∏ s, (M s (i s) (k s) : ℂ_[p])) * ∏ s, rho p N s (v s (k s)) := by sorry
