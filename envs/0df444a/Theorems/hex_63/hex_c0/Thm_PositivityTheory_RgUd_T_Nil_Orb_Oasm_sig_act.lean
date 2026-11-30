-- Prove2me | Theorems.hex_63.hex_c0.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_sig_act
-- name    : PositivityTheory.RgUd.T.Nil.Orb.Oasm.sig_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:28:40.964376+00:00
-- url     : https://prove2.me/theorems/63c0cc10-6490-5fe8-a5d3-75c76d734445
-- title:
--   Oasm: sig act
-- statement:
--   The Oasm construction uses the sig act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/SupportedComposition/ProjectionOfOrbitClosure.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/SupportedComposition/ProjectionOfOrbitClosure.lean#L101-L108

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
variable (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
variable {Z}

theorem PositivityTheory.RgUd.T.Nil.Orb.Oasm.sig_act (h2 : FibZN (k := k)) (hZ : CR Z) (t : kˣ) {g : GL (Fin n) k} (hg : g ∈ Gz Z) (p : Sp k n) :
    sig Z t (act g p) = act g (sig Z t p) := by sorry
