-- Prove2me | Theorems.hex_66.hex_e8.Thm_P2M_GlobalTheory_TwU_LawAll_cz_tPull__93d9f5ecedc5
-- name    : P2M_GlobalTheory_TwU_LawAll_cz_tPull__93d9f5ecedc5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:43:00.136303+00:00
-- url     : https://prove2.me/theorems/66e87ab6-39f0-547a-8462-2183f899c0ca
-- title:
--   P2 M Global Theory Tw U Law All cz t Pull  93d9f5ecedc5: P2 M Global Theory Tw U Law All cz t Pull  93d9f5ecedc5
-- statement:
--   The P2 M Global Theory Tw U Law All cz t Pull  93d9f5ecedc5 construction uses the P2 M Global Theory Tw U Law All cz t Pull  93d9f5ecedc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L411-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L411-L429

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {D : D7}
open Classical

theorem P2M_GlobalTheory_TwU_LawAll_cz_tPull__93d9f5ecedc5 (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ} (e : Matrix (Fin N) (Fin N) D.host.E)
    (x y : D.what₂.Tau × Fin N' × Fin N) :
    Formalism.L2.KerInert.PullbackComparison.cz D (Formalism.L2.KerInert.PullbackComparison.tPullL cc δ e (1 : Matrix (Fin N') (Fin N') D.host.E) (TaylorLogMetric.coordV D y)) x =
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then TaylorLogMetric.embT D x.1 (e y.2.2 x.2.2) else 0 := by sorry

alias «GlobalTheory».«TwU».«LawAll».«cz_tPull'» := P2M_GlobalTheory_TwU_LawAll_cz_tPull__93d9f5ecedc5
