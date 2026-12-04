-- Prove2me | Theorems.hex_b6.hex_2a.Thm_GlobalTheory_LocalApprox_tendsto_mix
-- name    : GlobalTheory.LocalApprox.tendsto_mix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:42.638052+00:00
-- url     : https://prove2.me/theorems/b62ab0a1-9d31-5b8d-b151-ed1c6c656191
-- title:
--   Local Approx: tendsto mix
-- statement:
--   The Local Approx construction uses the tendsto mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean#L138-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean#L138-L148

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

theorem GlobalTheory.LocalApprox.tendsto_mix [TopologicalSpace A] [IsTopologicalRing A] {ι : Type} {l : Filter ι} {f : ι → A} {e : A}
    (hf : Tendsto f l (𝓝 e)) (a : Matrix n n A) (ha : ∀ i j, e * (a - 1) i j = (a - 1) i j) :
    Tendsto (fun s => f s • a + (1 - f s) • (1 : Matrix n n A)) l (𝓝 a) := by sorry
