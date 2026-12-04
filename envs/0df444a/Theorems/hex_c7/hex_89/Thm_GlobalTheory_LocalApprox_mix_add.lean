-- Prove2me | Theorems.hex_c7.hex_89.Thm_GlobalTheory_LocalApprox_mix_add
-- name    : GlobalTheory.LocalApprox.mix_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:16.780765+00:00
-- url     : https://prove2.me/theorems/c789499e-88b3-5d20-8534-f2a3a093b661
-- title:
--   Local Approx: mix add
-- statement:
--   The Local Approx construction uses the mix add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean#L121-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean#L121-L129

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

theorem GlobalTheory.LocalApprox.mix_add {f f' : A} (h : f * f' = 0) (a : Matrix n n A) :
    (f • a + (1 - f) • (1 : Matrix n n A)) * (f' • a + (1 - f') • (1 : Matrix n n A)) =
      (f + f') • a + (1 - (f + f')) • (1 : Matrix n n A) := by sorry
