-- Prove2me | Theorems.hex_a3.hex_aa.Thm_GlobalTheory_MiTop_FirstVec_sum_scal
-- name    : GlobalTheory.MiTop.FirstVec.sum_scal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:54:52.721292+00:00
-- url     : https://prove2.me/theorems/a3aa5928-4e4e-5f5e-ae53-dd90ec4c63f2
-- title:
--   First Vec: sum scal
-- statement:
--   The First Vec construction uses the sum scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L78-L81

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

theorem GlobalTheory.MiTop.FirstVec.sum_scal (f : Fin ρ → Fin ρ → R) (s : R) :
    ∑ p : Fin ρ, ∑ q : Fin ρ, (if q.1 = p.1 + 1 then Matrix.of (fun p q => s * f p q) p q else 0) =
      s * ∑ p : Fin ρ, ∑ q : Fin ρ, (if q.1 = p.1 + 1 then f p q else 0) := by sorry
