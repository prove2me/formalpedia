-- Prove2me | Theorems.hex_b5.hex_b8.Thm_GlobalTheory_NatAtStd_inv_op
-- name    : GlobalTheory.NatAtStd.inv_op
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:34:18.225062+00:00
-- url     : https://prove2.me/theorems/b5b8d893-78dd-54c0-a88f-ac491a42f733
-- title:
--   Nat At Std: inv op
-- statement:
--   The Nat At Std construction uses the inv op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyStandardLatticesEqBaseVector.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyStandardLatticesEqBaseVector.lean#L102-L112

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_70.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyStandardLatticesEqBaseVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.NatAtStd
variable (D : D7) (T : TaylorLogMetric.Tor D) {N N' : ℕ}

theorem GlobalTheory.NatAtStd.inv_op (x : TaylorLogMetric.VC D N N') (G : TaylorLogMetric.VC D N N' → ℂ) (z : TaylorLogMetric.VC D N N') :
    TaylorLogMetric.al D T (-x) * TaylorLogMetric.U D T (-x) (fun w => TaylorLogMetric.al D T x * TaylorLogMetric.U D T x G w) z = G z := by sorry
