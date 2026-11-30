-- Prove2me | Theorems.hex_b6.hex_0b.Thm_P2M_PositivityTheory_RgUd_T_Nil_Orb_Ozn_continuous_entry__ea5156b87e4d
-- name    : P2M_PositivityTheory_RgUd_T_Nil_Orb_Ozn_continuous_entry__ea5156b87e4d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:00:42.949638+00:00
-- url     : https://prove2.me/theorems/b60bd2c1-871c-5b3a-b42e-d22b7f391c71
-- title:
--   P2 M Positivity Theory Rg Ud T Nil Orb Ozn continuous entry  ea5156b87e4d: P2 M Positivity Theory Rg Ud T Nil Orb Ozn continuous entry  ea5156b87e4d
-- statement:
--   The P2 M Positivity Theory Rg Ud T Nil Orb Ozn continuous entry  ea5156b87e4d construction uses the P2 M Positivity Theory Rg Ud T Nil Orb Ozn continuous entry  ea5156b87e4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/CompactPowers/ExistsPowSmulMemOfIsCompact.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/CompactPowers/ExistsPowSmulMemOfIsCompact.lean#L27-L28

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_30.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisExtra
import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ValuativeRel Topology Filter Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Ozn
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem P2M_PositivityTheory_RgUd_T_Nil_Orb_Ozn_continuous_entry__ea5156b87e4d (i j : Fin n) : Continuous fun M : Matrix (Fin n) (Fin n) k => M i j := by sorry

alias «PositivityTheory».«RgUd».«T».«Nil».«Orb».«Ozn».«continuous_entry'» := P2M_PositivityTheory_RgUd_T_Nil_Orb_Ozn_continuous_entry__ea5156b87e4d
