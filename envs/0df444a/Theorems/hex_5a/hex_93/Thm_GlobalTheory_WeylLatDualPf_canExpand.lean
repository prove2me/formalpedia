-- Prove2me | Theorems.hex_5a.hex_93.Thm_GlobalTheory_WeylLatDualPf_canExpand
-- name    : GlobalTheory.WeylLatDualPf.canExpand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:57:07.04237+00:00
-- url     : https://prove2.me/theorems/5a931937-e196-553e-8828-8b0b5949ee4b
-- title:
--   Weyl Lat Dual Pf: can Expand
-- statement:
--   The Weyl Lat Dual Pf construction uses the can Expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylLatticeDualityPadicMinors.lean#L102-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylLatticeDualityPadicMinors.lean#L102-L130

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

theorem GlobalTheory.WeylLatDualPf.canExpand (p : ℕ) [Fact p.Prime] {Lt T : Type} [Fintype Lt] [DecidableEq Lt] (e : Lt → T) (N : ℕ)
    (nu : Lt → YoungDiagram) (hY : ∀ s, (nu s).colLen 0 ≤ N)
    (φ : Module.Dual ℂ_[p] (MvPolynomial (Lt × ℕ × Fin N) ℂ_[p])) (y : T → Matrix (Fin N) (Fin N) ℂ_[p]) :
    φ (WeylLatticeDuality.DeX N nu fun s => WeylLatticeDuality.colsOf (y (e s))) =
      ∑ J : (∀ s, ∀ c : Fin ((nu s).rowLen 0), Fin ((nu s).colLen c) ↪o Fin N),
        φ (map (Int.castRingHom ℂ_[p]) (WeylLatticeDuality.nablaX N nu J)) *
          ∏ s, eval (fun k : Fin N × Fin N => y (e s) k.1 k.2)
            (map (Int.castRingHom ℂ_[p]) (GlobalTheory.WeylMinorDual.colProd ℤ N (nu s) (hY s) (J s))) := by sorry
