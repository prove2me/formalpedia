-- Prove2me | Theorems.hex_4b.hex_a4.Thm_Formalism_L2_G_Model_latBasis
-- name    : Formalism.L2.G.Model.latBasis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:36:48.574053+00:00
-- url     : https://prove2.me/theorems/4ba42bdd-5f0c-4f75-af49-aeedf02b2e06
-- title:
--   Model: lat Basis
-- statement:
--   The Model construction uses the lat Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideLat.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideLat.lean#L26-L40

import Definitions.hex_3b.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
import Definitions.hex_bf.hex_c3.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideLat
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

theorem Formalism.L2.G.Model.latBasis {O Kf : Type} [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf]
    (hinj : Function.Injective (algebraMap O Kf)) (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hM : IsUnit M.det) :
    ∃ Z : Module.Basis ↥(ssIdx (m + 1) (m + 1) (nuOf lam)) Kf ↥(dualWeyl Kf (m + 1) (m + 1) (nuOf lam)),
      Submodule.span O (Set.range fun i => ((Z i : ↥(dualWeyl Kf (m + 1) (m + 1) (nuOf lam))) :
        MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)) = nablaLTw O Kf m lam M := by sorry
