-- Prove2me | Theorems.hex_c7.hex_00.Thm_Formalism_L2_G_Model_mem_span_of_coord
-- name    : Formalism.L2.G.Model.mem_span_of_coord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:13:12.253288+00:00
-- url     : https://prove2.me/theorems/c7007f4a-de52-4319-bd85-4f9d710d0c50
-- title:
--   Model: mem span of coord
-- statement:
--   The Model construction uses the mem span of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/DualInclusionLattices.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/DualInclusionLattices.lean#L30-L43

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems

theorem Formalism.L2.G.Model.mem_span_of_coord {O Kf V : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module Kf V]
    [Module O V] [IsScalarTower O Kf V] {I : Type} [Finite I] (x : Module.Basis I Kf V) (a : I → Kf)
    (ha : ∀ i, a i ≠ 0) (F : V) (hF : ∀ i, (a i)⁻¹ * x.coord i F ∈ Set.range (algebraMap O Kf)) :
    F ∈ Submodule.span O (Set.range fun i => a i • x i) := by sorry
