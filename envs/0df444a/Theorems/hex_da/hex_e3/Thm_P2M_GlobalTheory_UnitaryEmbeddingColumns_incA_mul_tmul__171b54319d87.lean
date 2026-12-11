-- Prove2me | Theorems.hex_da.hex_e3.Thm_P2M_GlobalTheory_UnitaryEmbeddingColumns_incA_mul_tmul__171b54319d87
-- name    : P2M_GlobalTheory_UnitaryEmbeddingColumns_incA_mul_tmul__171b54319d87
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:36:10.163757+00:00
-- url     : https://prove2.me/theorems/dae32ce1-9a88-57b1-91c4-4353d3b5fe34
-- title:
--   P2 M Global Theory Unitary Embedding Columns inc A mul tmul  171b54319d87: P2 M Global Theory Unitary Embedding Columns inc A mul tmul  171b54319d87
-- statement:
--   The P2 M Global Theory Unitary Embedding Columns inc A mul tmul  171b54319d87 construction uses the P2 M Global Theory Unitary Embedding Columns inc A mul tmul  171b54319d87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnMemLatticeIffIdeal.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnMemLatticeIffIdeal.lean#L19-L22

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_b6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnMemLatticeIffIdeal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.ChiGrid
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnitaryEmbeddingColumns
open GlobalTheory.FinPl GlobalTheory.SeeSaw

theorem P2M_GlobalTheory_UnitaryEmbeddingColumns_incA_mul_tmul__171b54319d87 {D : D7} (e : D.host.E) (y : AF D.host.F) (z : D.host.E) :
    incA D e * (y ⊗ₜ[D.host.F] z) = y ⊗ₜ[D.host.F] (e * z) := by sorry

alias «GlobalTheory».«UnitaryEmbeddingColumns».«incA_mul_tmul'» := P2M_GlobalTheory_UnitaryEmbeddingColumns_incA_mul_tmul__171b54319d87
