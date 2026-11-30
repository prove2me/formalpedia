-- Prove2me | Theorems.hex_c6.hex_2b.Thm_Formalism_L2_G_Model_steps_gen
-- name    : Formalism.L2.G.Model.steps_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:16:28.93707+00:00
-- url     : https://prove2.me/theorems/c62b878a-4352-5228-8ffe-f61ea1ce384f
-- title:
--   Model: steps gen
-- statement:
--   The Model construction uses the steps gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/OperatorsPreserveLattices.lean#L236-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/OperatorsPreserveLattices.lean#L236-L268

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_fc.hex_4f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LEhwLemmas
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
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
variable {p : ℕ}

theorem Formalism.L2.G.Model.steps_gen (G : GAtP p) (v : Fin G.P.nV)
    (Φ : (Fin (G.P.m + 1) → ℤ) → Submodule G.O (Fin (G.P.m + 1) → G.Kf) →
      Submodule G.O (MvPolynomial (Fin (G.P.m + 1) × Fin (G.P.m + 1)) G.Kf))
    (hΦ : ∀ (lam : Fin (G.P.m + 1) → ℤ), Antitone lam → ∀ g : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) G.Kf,
      IsUnit g.det → ∀ F ∈ Φ lam (colSpan G.O g),
        (algebraMap G.O G.Kf G.P.w ^ (∑ i : Fin (G.P.m + 1) with i.val < G.P.r, lam i)) • F ∈
          Φ lam (colSpan G.O (g * lb_D (G.P.m + 1) G.P.r (algebraMap G.O G.Kf G.P.w))))
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) (he : IsEdge p (G.P.n' v) G.P.r e) :
    ∀ P ∈ tensorLat G.O G.Kf (fun s : Fin (G.P.n' v) =>
        Φ (lamAt (G.P.lam0 v) s) (extO G.O (G.P.ι v) (G.P.σ v) s.val e.src)),
      ((p : G.Kf) ^ G.P.ArV v) • P ∈ tensorLat G.O G.Kf (fun s : Fin (G.P.n' v) =>
        Φ (lamAt (G.P.lam0 v) s) (extO G.O (G.P.ι v) (G.P.σ v) s.val e.tgt)) := by sorry
