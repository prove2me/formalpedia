-- Prove2me | Theorems.hex_75.hex_49.Thm_GlobalTheory_MiTop_FirstVec_pX_Z
-- name    : GlobalTheory.MiTop.FirstVec.pX_Z
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:55:04.488931+00:00
-- url     : https://prove2.me/theorems/7549c1e6-1204-58fe-b3c1-53113a4d9325
-- title:
--   First Vec: p X Z
-- statement:
--   The First Vec construction uses the p X Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L128-L129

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
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.MiTop.FirstVec.pX_Z (d : HypDec S S₀ ρ) (y : Fin S₀.rank → AE D) : d.pX *ᵥ (d.j0 *ᵥ y) = 0 := by sorry
