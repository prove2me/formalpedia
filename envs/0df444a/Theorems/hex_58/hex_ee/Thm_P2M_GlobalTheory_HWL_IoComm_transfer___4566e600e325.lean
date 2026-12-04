-- Prove2me | Theorems.hex_58.hex_ee.Thm_P2M_GlobalTheory_HWL_IoComm_transfer___4566e600e325
-- name    : P2M_GlobalTheory_HWL_IoComm_transfer___4566e600e325
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:41.741477+00:00
-- url     : https://prove2.me/theorems/58ee133c-1b58-522b-a60c-cbb5c1c17626
-- title:
--   P2 M Global Theory HWL Io Comm transfer   4566e600e325: P2 M Global Theory HWL Io Comm transfer   4566e600e325
-- statement:
--   The P2 M Global Theory HWL Io Comm transfer   4566e600e325 construction uses the P2 M Global Theory HWL Io Comm transfer   4566e600e325 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionLayerIoCommutesFrobeniusGalois.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionLayerIoCommutesFrobeniusGalois.lean#L86-L91

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionLayerIoCommutesFrobeniusGalois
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
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoComm
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_HWL_IoComm_transfer___4566e600e325 {P : LocPrime l} (AI : LocAinf l P) (g : GQ l) (LL : FinExt l) {S : Type} [CommRing S]
    (f f' : RA LL →+* S)
    (hf : ∀ o w, f' (o ⊗ₜ[ℤ_[l]] w) = f (o ⊗ₜ[ℤ_[l]] AI.actW g w)) (x y : RA LL)
    (hxy : inclR LL y = AI.gRW LL g (inclR LL x)) : f y = f' x := by sorry

alias «GlobalTheory».«HWL».«IoComm».«transfer_γ» := P2M_GlobalTheory_HWL_IoComm_transfer___4566e600e325
