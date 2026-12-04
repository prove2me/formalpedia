-- Prove2me | Theorems.hex_85.hex_19.Thm_P2M_GlobalTheory_TwU_LawAll_serLaw__0c7efab6cb63
-- name    : P2M_GlobalTheory_TwU_LawAll_serLaw__0c7efab6cb63
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:35.26032+00:00
-- url     : https://prove2.me/theorems/85195387-955d-5a00-885e-4d337b681856
-- title:
--   P2 M Global Theory Tw U Law All ser Law  0c7efab6cb63: P2 M Global Theory Tw U Law All ser Law  0c7efab6cb63
-- statement:
--   The P2 M Global Theory Tw U Law All ser Law  0c7efab6cb63 construction uses the P2 M Global Theory Tw U Law All ser Law  0c7efab6cb63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L190-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L190-L206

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

theorem P2M_GlobalTheory_TwU_LawAll_serLaw__0c7efab6cb63 (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) {N N' : ℕ} (e : Matrix (Fin N) (Fin N) D.host.E)
    (H : TaylorLogMetric.VC D N N' → ℂ) (hH : Formalism.L2.KerInert.AlgEnt D H) :
    linSub (rMat cc δ lam e) (serP lam H) =
      serP lam (fun z => H (Formalism.L2.KerInert.tPull D (TaylorLogMetric.tor0 D cc δ) e (1 : Matrix (Fin N') (Fin N') D.host.E) z)) := by sorry

alias «GlobalTheory».«TwU».«LawAll».«serLaw'» := P2M_GlobalTheory_TwU_LawAll_serLaw__0c7efab6cb63
