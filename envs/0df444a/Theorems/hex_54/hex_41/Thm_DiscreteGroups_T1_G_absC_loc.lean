-- Prove2me | Theorems.hex_54.hex_41.Thm_DiscreteGroups_T1_G_absC_loc
-- name    : DiscreteGroups.T1.G.absC_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:29:38.847953+00:00
-- url     : https://prove2.me/theorems/5441dcb7-7200-50da-97ed-d12b05945780
-- title:
--   G: abs C loc
-- statement:
--   The G construction uses the abs C loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TwistSatHolds.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TwistSatHolds.lean#L14-L18

import Definitions.hex_29.hex_7b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CTZeroCut
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_83.hex_ed.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TwistSatHolds
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.LFun Formalism.UG GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem DiscreteGroups.T1.G.absC_loc (u : ℂ) (w : HeightOneSpectrum (𝓞 E)) (x : (w.adicCompletion E)ˣ) (n : ℤ)
    (hx : Valued.v (x : w.adicCompletion E) = WithZero.exp (-n)) :
    (((Model.absC E u).loc w x : ℂˣ) : ℂ) = Complex.exp (u * (-(n * Real.log (Ideal.absNorm w.asIdeal : ℕ)) : ℝ)) := by sorry
