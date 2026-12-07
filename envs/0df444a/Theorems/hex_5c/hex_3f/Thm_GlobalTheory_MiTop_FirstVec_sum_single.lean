-- Prove2me | Theorems.hex_5c.hex_3f.Thm_GlobalTheory_MiTop_FirstVec_sum_single
-- name    : GlobalTheory.MiTop.FirstVec.sum_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:54:32.73467+00:00
-- url     : https://prove2.me/theorems/5c3f8ae9-3347-5747-9b8f-936ef3673a65
-- title:
--   First Vec: sum single
-- statement:
--   The First Vec construction uses the sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L67-L76

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {R : Type} [CommRing R] {ρ : ℕ}

theorem GlobalTheory.MiTop.FirstVec.sum_single (i j : Fin ρ) (s : R) :
    ∑ p : Fin ρ, ∑ q : Fin ρ, (if q.1 = p.1 + 1 then Matrix.single i j s p q else 0) = s * if j.1 = i.1 + 1 then 1 else 0 := by sorry
