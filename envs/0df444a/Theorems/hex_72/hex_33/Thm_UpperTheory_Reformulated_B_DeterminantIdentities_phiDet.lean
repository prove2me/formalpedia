-- Prove2me | Theorems.hex_72.hex_33.Thm_UpperTheory_Reformulated_B_DeterminantIdentities_phiDet
-- name    : UpperTheory.Reformulated.B.DeterminantIdentities.phiDet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:28.48655+00:00
-- url     : https://prove2.me/theorems/72335426-2dc1-4c43-b38e-c4a36885110c
-- title:
--   Determinant Identities: phi Det
-- statement:
--   The Determinant Identities construction uses the phi Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DeterminantIdentities.lean#L329-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DeterminantIdentities.lean#L329-L406

import Mathlib
import Definitions.hex_76.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_RepAlg
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_64.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DeterminantIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial UpperTheory.V.W
open Polynomial UpperTheory.V.W UpperTheory.Reformulated.B.DeterminantIdentities

theorem UpperTheory.Reformulated.B.DeterminantIdentities.phiDet :
    ∀ {n : ℕ} {B A H G : Type} [inst : CommRing B] [inst_1 : CommRing A] [inst_2 : Group H] [inst_3 : Group G]
      [inst_4 : TopologicalSpace H] [IsTopologicalGroup H] [inst_6 : TopologicalSpace G] (I : Ideal B) [IsHausdorff I B]
      (f : B →+* A),
      Function.Injective (⇑f : B → A) →
        ∀ (π : H →* G),
          Function.Surjective (⇑π : H → G) →
            Topology.IsQuotientMap (⇑π : H → G) →
              ∀ (ρ : H →* Matrix (Fin n) (Fin n) A) (cp : H → Polynomial B),
                (∀ (g : H), Polynomial.map f (cp g) = ((ρ : H → Matrix (Fin n) (Fin n) A) g).charpoly) →
                  (∀ (j : ℕ), UpperTheory.V.Alg.AdicCont I fun (g : H) ↦ (cp g).coeff j) →
                    (∀ (U : Subgroup H), IsClosed (↑U : Set H) → ρ.ker ≤ U → π.ker ≤ U) →
                      ∃ (D : UpperTheory.V.W.GDet n B G),
                        (D.comap π).map f = UpperTheory.V.W.GDet.ofRep ρ ∧
                          (∀ (g : H), D.chi (MonoidAlgebra.single ((π : H → G) g) (1 : B)) = cp g) ∧ D.IsCont I := by sorry
