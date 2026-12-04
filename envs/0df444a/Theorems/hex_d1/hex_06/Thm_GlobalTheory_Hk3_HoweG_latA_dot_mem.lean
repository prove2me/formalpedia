-- Prove2me | Theorems.hex_d1.hex_06.Thm_GlobalTheory_Hk3_HoweG_latA_dot_mem
-- name    : GlobalTheory.Hk3.HoweG.latA_dot_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:30:29.592913+00:00
-- url     : https://prove2.me/theorems/d1065097-25a3-55b7-af1c-7011fe70c06f
-- title:
--   Howe G: lat A dot mem
-- statement:
--   The Howe G construction uses the lat A dot mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralPreimageAddImageEqLattice.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralPreimageAddImageEqLattice.lean#L18-L20

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_04.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSquareMatrixSpanColumnsIntegralStatement
import Definitions.hex_18.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralPreimageAddImageEqLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweG
open Matrix
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.HoweG.latA_dot_mem {ι : Type} [Fintype ι] {u w : ι → L} (hu : ∀ i, u i ∈ Formalism.UG.intL L)
    (hw : ∀ i, w i ∈ Formalism.UG.intL L) : u ⬝ᵥ w ∈ Formalism.UG.intL L := by sorry
