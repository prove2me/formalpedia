-- Prove2me | Theorems.hex_a9.hex_0a.Thm_Formalism_L2_G_ServJoint_level_subspace_image_mem
-- name    : Formalism.L2.G.ServJoint.level_subspace_image_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:33:45.582921+00:00
-- url     : https://prove2.me/theorems/a90abf72-00f3-5581-82fc-80973bba2669
-- title:
--   Serv Joint: level subspace image mem
-- statement:
--   The Serv Joint construction uses the level subspace image mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/LevelOperatorFixesImage.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/LevelOperatorFixesImage.lean#L17-L20

import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) {G : Type} [Group G] [Fintype G]
  (r : Representation K G S.Forms) (X : Finset (G → K)) (P : Subgroup G) (ψ : P →* Kˣ)

theorem Formalism.L2.G.ServJoint.level_subspace_image_mem (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (F : Fin (S.BaseDimension r X P ψ) → K) :
    (S.V0E r X P ψ).mulVec F ∈ LinearMap.range (S.gaMat r (idemOf X)).mulVecLin ⊓ S.lvlPart r P ψ := by sorry
