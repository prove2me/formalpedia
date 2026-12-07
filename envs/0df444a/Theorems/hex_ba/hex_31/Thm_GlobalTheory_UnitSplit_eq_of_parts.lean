-- Prove2me | Theorems.hex_ba.hex_31.Thm_GlobalTheory_UnitSplit_eq_of_parts
-- name    : GlobalTheory.UnitSplit.eq_of_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:04:05.404063+00:00
-- url     : https://prove2.me/theorems/ba31bf39-3f61-5d19-835f-2bb5e75aa5b7
-- title:
--   Unit Split: eq of parts
-- statement:
--   The Unit Split construction uses the eq of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqOfSplitPartAgreeSupportedAtSplitPlace.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqOfSplitPartAgreeSupportedAtSplitPlace.lean#L20-L22

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_b9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqOfSplitPartAgreeSupportedAtSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.UnitSplit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.UnitSplit.eq_of_parts {A : Type*} [CommRing A] {e f m m' o : A} (k1 : (e + f) * (m - o) = m - o)
    (k2 : (e + f) * (m' - o) = m' - o) (k3 : e * m = e * m') (k4 : f * m' = f * m) : m = m' := by sorry
