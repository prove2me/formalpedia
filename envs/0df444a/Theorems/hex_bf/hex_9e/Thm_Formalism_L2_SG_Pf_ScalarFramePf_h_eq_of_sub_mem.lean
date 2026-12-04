-- Prove2me | Theorems.hex_bf.hex_9e.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_eq_of_sub_mem
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.h_eq_of_sub_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:24:14.092273+00:00
-- url     : https://prove2.me/theorems/bf9e45c4-3ad0-553e-b0a0-752659680de5
-- title:
--   Scalar Frame Pf: h eq of sub mem
-- statement:
--   The Scalar Frame Pf construction uses the h eq of sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfA.lean#L69-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfA.lean#L69-L78

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)

theorem Formalism.L2.SG.Pf.ScalarFramePf.h_eq_of_sub_mem (S : Submodule E V) (hS : ∀ a ∈ S, ∀ b ∈ S, H.h a b = 0)
    {x x₂ y y₂ : V} (hx : x ∈ H.perp S) (hy : y ∈ H.perp S) (ha : x - x₂ ∈ S) (hb : y - y₂ ∈ S) :
    H.h x₂ y₂ = H.h x y := by sorry
