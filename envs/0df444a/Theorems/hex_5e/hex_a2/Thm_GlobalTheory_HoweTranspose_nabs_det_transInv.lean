-- Prove2me | Theorems.hex_5e.hex_a2.Thm_GlobalTheory_HoweTranspose_nabs_det_transInv
-- name    : GlobalTheory.HoweTranspose.nabs_det_transInv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:28.748341+00:00
-- url     : https://prove2.me/theorems/5ea2664f-ec4d-4b77-aafa-e80100e81dcf
-- title:
--   Howe Transpose: nabs det trans Inv
-- statement:
--   The Howe Transpose construction uses the nabs det trans Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OmQuotientTransposeInverse.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OmQuotientTransposeInverse.lean#L41-L45

import Mathlib
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_23.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTransposeInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HoweTranspose
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.HoweTranspose.nabs_det_transInv {m : ℕ} (θ : GL (Fin m) k →* GL (Fin m) k)
    (hθ : ∀ g, (θ g).val = (g⁻¹).val.transpose) (g : GL (Fin m) k) :
    nabs k (Matrix.GeneralLinearGroup.det (θ g)) = (nabs k (Matrix.GeneralLinearGroup.det g))⁻¹ := by sorry
