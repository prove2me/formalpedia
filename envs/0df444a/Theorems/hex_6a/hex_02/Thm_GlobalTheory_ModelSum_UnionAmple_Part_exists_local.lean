-- Prove2me | Theorems.hex_6a.hex_02.Thm_GlobalTheory_ModelSum_UnionAmple_Part_exists_local
-- name    : GlobalTheory.ModelSum.UnionAmple.Part.exists_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:38:49.158114+00:00
-- url     : https://prove2.me/theorems/6a024938-d8b1-4fc1-bb46-47ffd11335fe
-- title:
--   Part: exists local
-- statement:
--   The Part construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAmpleCechLineBundleDisjointUnionPushforward.lean#L104-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAmpleCechLineBundleDisjointUnionPushforward.lean#L104-L124

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
import Definitions.hex_92.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.ModelSum
noncomputable section
open GlobalTheory GlobalTheory.ModelSum GlobalTheory.ModelSum.UnionAmple
variable {Z Z' : Scheme.{0}}
variable {f : Z' ⟶ Z} {A : LB Z'} {C : LB Z} {e : A.ι → C.ι}

theorem GlobalTheory.ModelSum.UnionAmple.Part.exists_local [IsOpenImmersion f] (h : Part f A C e) {d : ℕ} (s : H0 A d) (J : Fin 1 → C.ι) :
    ∃ t : Γ(Z, LB.wchart C (fun _ : Fin 1 => 𝟙 Z) J),
      (∀ i y, e i = J 0 → y ∈ A.U i → gs f y _ t = gs (𝟙 Z') y _ (s.f fun _ => i)) ∧
      ∀ x, x ∉ Set.range f → gs (𝟙 Z) x _ t = 0 := by sorry
