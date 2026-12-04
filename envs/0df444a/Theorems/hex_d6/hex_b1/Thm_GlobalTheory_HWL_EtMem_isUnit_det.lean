-- Prove2me | Theorems.hex_d6.hex_b1.Thm_GlobalTheory_HWL_EtMem_isUnit_det
-- name    : GlobalTheory.HWL.EtMem.isUnit_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:51:15.843711+00:00
-- url     : https://prove2.me/theorems/d6b1887f-8196-57c4-9193-9c0ae11d6a9f
-- title:
--   Et Mem: is Unit det
-- statement:
--   The Et Mem construction uses the is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WittTwistInvariantBasisChange.lean#L36-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WittTwistInvariantBasisChange.lean#L36-L59

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInterStatement
import Definitions.hex_ea.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWachStatement
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTwistInvariantBasisChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.EtMem
variable {E S D M : Type} [CommRing E] [CommRing S] [AddCommGroup D] [Module E D] [AddCommGroup M] [Module S M]

theorem GlobalTheory.HWL.EtMem.isUnit_det {r : ℕ} (e : Module.Basis (Fin r) S M) (φ : S → S) (Φ : M →+ M)
    (hΦ : ∀ c m, Φ (c • m) = φ c • Φ m) (hsp : Submodule.span S {m | Φ m = m} = ⊤) :
    IsUnit (Matrix.of fun i k => e.repr (Φ (e k)) i).det := by sorry
