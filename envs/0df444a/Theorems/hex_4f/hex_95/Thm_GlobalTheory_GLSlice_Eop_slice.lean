-- Prove2me | Theorems.hex_4f.hex_95.Thm_GlobalTheory_GLSlice_Eop_slice
-- name    : GlobalTheory.GLSlice.Eop_slice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:46:52.35588+00:00
-- url     : https://prove2.me/theorems/4f95a13f-aa5d-5545-8ef4-ba55f3ddb36e
-- title:
--   GLSlice: Eop slice
-- statement:
--   The GLSlice construction uses the Eop slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L281-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L281-L290

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b : ℕ} (f : Fin b ↪ Fin a)

theorem GlobalTheory.GLSlice.Eop_slice (g : GA E a) (ψ : Sm E a) (τ : E →+* ℂ) (p q : Fin b) :
    Eop τ p q (slice f g ψ) = slice f g (Eop τ (f p) (f q) ψ) := by sorry
