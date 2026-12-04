-- Prove2me | Theorems.hex_a7.hex_53.Thm_GlobalTheory_HWL_InvCont_to_letters
-- name    : GlobalTheory.HWL.InvCont.to_letters
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:31.489346+00:00
-- url     : https://prove2.me/theorems/a7530922-1cb1-5832-9ec6-f684723f0877
-- title:
--   Inv Cont: to letters
-- statement:
--   The Inv Cont construction uses the to letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L260-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L260-L288

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {O L : Type} [CommRing O] [Field L] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L] [Algebra O L]
  [IsScalarTower ℤ_[l] O L]

theorem GlobalTheory.HWL.InvCont.to_letters (s r n m m' : ℕ) {I : Type} [CommGroup I] (c : I → ℤ_[l]) (i₀ : I) (Q : LetA O n)
    (hQ : ∀ k, Q k = QQ l O s) (Gm : I → Matrix (Fin r) (Fin r) (LetA O n))
    (Pm Pm' : Matrix (Fin r) (Fin r) (LetA O n))
    (hmul : ∀ g h, Gm (g * h) = Gm g * (Gm h).map (letγ (act l O (c g))))
    (hP : Pm * Pm' = Q ^ m' • (1 : Matrix (Fin r) (Fin r) (LetA O n)))
    (hGP : (letγ (act l O (c i₀)) Q ^ m) • (Pm * (Gm i₀).map (letφ (phi l O))) =
      (Q ^ m) • (Gm i₀ * Pm.map (letγ (act l O (c i₀))))) :
    (∀ g k, (Gm i₀).map (· k) * ((Gm g).map (· k)).map (act l _ (c i₀)) =
      (Gm g).map (· k) * ((Gm i₀).map (· k)).map (act l _ (c g))) ∧
    (∀ k, Pm.map (· k) * Pm'.map (· k) = QQ l O s ^ m' • (1 : Matrix (Fin r) (Fin r) (PowerSeries O))) ∧
    ∀ k, act l _ (c i₀) (QQ l O s) ^ m • (Pm.map (· k) * ((Gm i₀).map (· (k - 1))).map (phi l _)) =
      QQ l O s ^ m • ((Gm i₀).map (· k) * (Pm.map (· k)).map (act l _ (c i₀))) := by sorry
