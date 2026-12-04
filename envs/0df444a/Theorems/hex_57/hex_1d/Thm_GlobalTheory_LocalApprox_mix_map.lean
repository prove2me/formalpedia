-- Prove2me | Theorems.hex_57.hex_1d.Thm_GlobalTheory_LocalApprox_mix_map
-- name    : GlobalTheory.LocalApprox.mix_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:04:57.487154+00:00
-- url     : https://prove2.me/theorems/571debdc-f747-5d5a-b54a-f044a7f86f33
-- title:
--   Local Approx: mix map
-- statement:
--   The Local Approx construction uses the mix map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean#L115-L119

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n]

theorem GlobalTheory.LocalApprox.mix_map (ψ : A →+* B) (f : A) (a : Matrix n n A) :
    (f • a + (1 - f) • (1 : Matrix n n A)).map ψ = ψ f • a.map ψ + (1 - ψ f) • (1 : Matrix n n B) := by sorry
