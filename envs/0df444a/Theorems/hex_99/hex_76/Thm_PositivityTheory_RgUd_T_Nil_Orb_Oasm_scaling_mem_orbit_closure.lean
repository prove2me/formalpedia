-- Prove2me | Theorems.hex_99.hex_76.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_scaling_mem_orbit_closure
-- name    : PositivityTheory.RgUd.T.Nil.Orb.Oasm.scaling_mem_orbit_closure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:02:04.814825+00:00
-- url     : https://prove2.me/theorems/997623b7-4fe3-5a84-8b04-9e8a683e95f1
-- title:
--   Oasm: scaling mem orbit closure
-- statement:
--   The Oasm construction uses the scaling mem orbit closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/SupportedComposition/ProjectionOfOrbitClosure.lean#L280-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/SupportedComposition/ProjectionOfOrbitClosure.lean#L280-L287

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil Set Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Oasm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instT2k'
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}

theorem PositivityTheory.RgUd.T.Nil.Orb.Oasm.scaling_mem_orbit_closure (h2 : FibZN (k := k)) (hZ : CR Z) {c : Matrix (Fin n) (Fin n) k} (hc : c ∈ Z) (t : kˣ)
    {q : Sp k n} (hq : q ∈ C0 Z c) : sig Z t q ∈ C0 Z c := by sorry
