-- Prove2me | Theorems.hex_c0.hex_7d.Thm_GlobalTheory_RegSch_Inhab_exists_scalars
-- name    : GlobalTheory.RegSch.Inhab.exists_scalars
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:14:30.247223+00:00
-- url     : https://prove2.me/theorems/c07d2717-4202-5f41-874a-f4e5740db789
-- title:
--   Inhab: exists scalars
-- statement:
--   The Inhab construction uses the exists scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L118-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L118-L142

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}

theorem GlobalTheory.RegSch.Inhab.exists_scalars (D : D7) : ∃ s u : AE D, cA D s = s ∧ cA D u = u ∧ 2 * (s * u) = 1 ∧
    (∀ w, compInf D.host.F D.host.E w (2 * (s * s)) = 1) ∧ ∀ w, compInf D.host.F D.host.E w (2 * (u * u)) = 1 := by sorry
