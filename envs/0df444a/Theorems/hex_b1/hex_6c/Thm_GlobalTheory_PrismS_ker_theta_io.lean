-- Prove2me | Theorems.hex_b1.hex_6c.Thm_GlobalTheory_PrismS_ker_theta_io
-- name    : GlobalTheory.PrismS.ker_theta_io
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:00:46.709658+00:00
-- url     : https://prove2.me/theorems/b16cbd7f-7849-5e62-8030-ae53515d0a98
-- title:
--   Prism S: ker theta io
-- statement:
--   The Prism S construction uses the ker theta io property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachPrismOverIntegers.lean#L152-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachPrismOverIntegers.lean#L152-L183

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfMapEqZero
import Definitions.hex_94.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicIntegersEqWittZetaSubOneStatement
import Definitions.hex_f7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueUnramifiedIntegersCoordsBasisStatement
import Definitions.hex_6c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachInclusionPowerSeriesIntoOneTmulAinfStatement
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_a5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinf
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachPrismOverIntegers
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.Cyc PowerSeries
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PrismS
variable {l : ℕ} [hl : Fact l.Prime]
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {LL : FinExt l} {Γ : GamS P K s LL}
variable {AI : LocAinf l P} {R : WSer Γ} (I : IoS AI R) {io : (WK K)⟦X⟧ →+* Ainf l}

theorem GlobalTheory.PrismS.ker_theta_io (AI : LocAinf l P) (hs : 1 ≤ s) (hK : K.1 ≤ Ks K s) (io : (WK K)⟦X⟧ →+* Ainf l)
    (hX : io X = WittVector.teichmuller l (AI.εroot s) - 1)
    (hC : ∀ w : WK K, Formalism.Per.θ l (io (C w)) = intToOC (unr K) w) :
    RingHom.ker ((Formalism.Per.θ l).comp io) = Ideal.span {QQ l (WK K) s} ∧
      ∀ x, ∃ a, (Formalism.Per.θ l).comp io a = intToOC K x := by sorry
