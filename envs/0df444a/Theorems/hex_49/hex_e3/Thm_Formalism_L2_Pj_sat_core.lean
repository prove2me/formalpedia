-- Prove2me | Theorems.hex_49.hex_e3.Thm_Formalism_L2_Pj_sat_core
-- name    : Formalism.L2.Pj.sat_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:38:00.914647+00:00
-- url     : https://prove2.me/theorems/49e3f1e7-b87a-4bfc-88d0-3ad478cdbcff
-- title:
--   Pj: sat core
-- statement:
--   The Pj construction uses the sat core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L299-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L299-L365

import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Module
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
variable {G : Over X0} [GrpObj G]
variable [IsCommMonObj G]

theorem Formalism.L2.Pj.sat_core [IsDomain S] {d m : ℕ} (D : Fin d → (overAt x0 (DualNumber S) ⟶ G)) (hD : ∀ j, smT x0 0 (D j) = 1)
    (hDb : ∀ W, smT x0 0 W = 1 → ∃! p : Fin d → S, W = combT x0 D p) (u : Fin m → Fin d → S)
    {K : Type} (φ : K → (G ⟶ G)) (hφ : ∀ k, IsMonHom (φ k)) (z : K → S)
    (hU : ∀ i k, combT x0 D (u i) ≫ φ k = smT x0 (z k) (combT x0 D (u i)))
    (hb : ∀ W, smT x0 0 W = 1 → (∀ k, W ≫ φ k = smT x0 (z k) W) →
      ∃! g : Fin m → S, W = combT x0 (fun i => combT x0 D (u i)) g) :
    LinearIndependent S u ∧ ∀ (v : Fin d → S) (a : S), a ≠ 0 → a • v ∈ Submodule.span S (Set.range u) →
      v ∈ Submodule.span S (Set.range u) := by sorry
