-- Prove2me | Theorems.hex_80.hex_78.Thm_P2M_GlobalTheory_Hk3_GramConv_hform_int__62e3a56c17ec
-- name    : P2M_GlobalTheory_Hk3_GramConv_hform_int__62e3a56c17ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:04.401266+00:00
-- url     : https://prove2.me/theorems/8078214f-91bc-5f7d-9178-3d2a00dcd3b5
-- title:
--   P2 M Global Theory Hk3 Gram Conv hform int  62e3a56c17ec: P2 M Global Theory Hk3 Gram Conv hform int  62e3a56c17ec
-- statement:
--   The P2 M Global Theory Hk3 Gram Conv hform int  62e3a56c17ec construction uses the P2 M Global Theory Hk3 Gram Conv hform int  62e3a56c17ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassEqOfSigmaHermitianFormBounds.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassEqOfSigmaHermitianFormBounds.lean#L55-L62

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_5b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramClassEqOfSigmaHermitianFormBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.GramConv
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_Hk3_GramConv_hform_int__62e3a56c17ec (σ : L →+* L) (hv : ∀ x, Valued.v (σ x) = Valued.v x) {n : ℕ} {J : Matrix (Fin n) (Fin n) L}
    (hJ : ∀ i j, J i j ∈ Formalism.UG.intL L) {u w : Fin n → L} (hu : ∀ i, u i ∈ Formalism.UG.intL L)
    (hw : ∀ i, w i ∈ Formalism.UG.intL L) : Formalism.UG.hform σ J u w ∈ Formalism.UG.intL L := by sorry

alias «GlobalTheory».«Hk3».«GramConv».«hform_int'» := P2M_GlobalTheory_Hk3_GramConv_hform_int__62e3a56c17ec
