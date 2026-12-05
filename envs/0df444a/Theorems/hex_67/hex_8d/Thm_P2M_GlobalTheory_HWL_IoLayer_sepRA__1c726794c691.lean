-- Prove2me | Theorems.hex_67.hex_8d.Thm_P2M_GlobalTheory_HWL_IoLayer_sepRA__1c726794c691
-- name    : P2M_GlobalTheory_HWL_IoLayer_sepRA__1c726794c691
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:23.740189+00:00
-- url     : https://prove2.me/theorems/678d904a-7837-54ba-bcc7-a8f530469730
-- title:
--   P2 M Global Theory HWL Io Layer sep RA  1c726794c691: P2 M Global Theory HWL Io Layer sep RA  1c726794c691
-- statement:
--   The P2 M Global Theory HWL Io Layer sep RA  1c726794c691 construction uses the P2 M Global Theory HWL Io Layer sep RA  1c726794c691 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichPow.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichPow.lean#L15-L21

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_ac.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}

theorem P2M_GlobalTheory_HWL_IoLayer_sepRA__1c726794c691 (LL : FinExt l) (e : OCb l) (he : ¬ IsUnit (e - 1)) (t : RA LL)
    (ht : (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] WittVector.teichmuller l e = t) (x : RA LL)
    (hx : ∀ k, (t - 1) ^ k ∣ x) : x = 0 := by sorry

alias «GlobalTheory».«HWL».«IoLayer».«sepRA'» := P2M_GlobalTheory_HWL_IoLayer_sepRA__1c726794c691
