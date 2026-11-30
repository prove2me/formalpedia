-- Prove2me | Theorems.hex_63.hex_50.Thm_GlobalTheory_HalfIdem_exists_sqrt_adele
-- name    : GlobalTheory.HalfIdem.exists_sqrt_adele
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:09:37.287296+00:00
-- url     : https://prove2.me/theorems/6350a95e-c50a-5764-bc21-c23187966a63
-- title:
--   Half Idem: exists sqrt adele
-- statement:
--   The Half Idem construction uses the exists sqrt adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlacesSelectingAdelicIdempotent.lean#L30-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlacesSelectingAdelicIdempotent.lean#L30-L50

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_5e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlacesSelectingAdelicIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfIdem
open GlobalTheory.SplitIdem
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.HalfIdem.exists_sqrt_adele (d : ℕ) : ∃ s ι : Af F, ∀ v,
    (evalV F v ι = 1 ∧ evalV F v s * evalV F v s = -(d : Fv F v)) ∨
    (evalV F v ι = 0 ∧ evalV F v s = 0 ∧ ∀ y : Fv F v, y * y ≠ -(d : Fv F v)) := by sorry
