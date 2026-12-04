-- Prove2me | Theorems.hex_4d.hex_1a.Thm_GroundTheory_Automorphic_GL2Classical_finite_range_of_isOpen_stabilizer
-- name    : GroundTheory.Automorphic.GL2Classical.finite_range_of_isOpen_stabilizer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:50:58.138927+00:00
-- url     : https://prove2.me/theorems/4d1a5bbf-5993-5ebe-a2da-a7ef69269f32
-- title:
--   GL2 Classical: finite range of is Open stabilizer
-- statement:
--   The GL2 Classical construction uses the finite range of is Open stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L20-L36

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.finite_range_of_isOpen_stabilizer {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) {v : V}
    (hv : IsOpen (stabilizerOf ρ v : Set G)) (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    (Set.range fun k : K => ρ k v).Finite := by sorry
