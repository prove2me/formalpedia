-- Prove2me | Theorems.hex_d5.hex_0b.Thm_P2M_GlobalTheory_SelfDualUnip_cT_add__8ac747aa7d3e
-- name    : P2M_GlobalTheory_SelfDualUnip_cT_add__8ac747aa7d3e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:31.311927+00:00
-- url     : https://prove2.me/theorems/d50be384-cde4-5d16-b864-56ff345f4ec5
-- title:
--   P2 M Global Theory Self Dual Unip c T add  8ac747aa7d3e: P2 M Global Theory Self Dual Unip c T add  8ac747aa7d3e
-- statement:
--   The P2 M Global Theory Self Dual Unip c T add  8ac747aa7d3e construction uses the P2 M Global Theory Self Dual Unip c T add  8ac747aa7d3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SelfDualOneAddSkewHermitianMulLattice.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SelfDualOneAddSkewHermitianMulLattice.lean#L13-L15

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_c1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOneAddSkewHermitianMulLattice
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
open GlobalTheory GlobalTheory.SelfDualUnip
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_SelfDualUnip_cT_add__8ac747aa7d3e (σ : L →+* L) {n : ℕ} (X Y : Matrix (Fin n) (Fin n) L) :
    Formalism.UG.cT σ (X + Y) = Formalism.UG.cT σ X + Formalism.UG.cT σ Y := by sorry

alias «GlobalTheory».«SelfDualUnip».«cT_add'» := P2M_GlobalTheory_SelfDualUnip_cT_add__8ac747aa7d3e
