-- Prove2me | Theorems.hex_6e.hex_1c.Thm_UpperTheory_Reformulated_B_CayleyHamiltonSymmetric_detRep
-- name    : UpperTheory.Reformulated.B.CayleyHamiltonSymmetric.detRep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:31.780254+00:00
-- url     : https://prove2.me/theorems/6e1c59d3-0ab2-4594-af07-c61c9c8feb78
-- title:
--   Cayley Hamilton Symmetric: det Rep
-- statement:
--   The Cayley Hamilton Symmetric construction uses the det Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CayleyHamiltonSymmetric.lean#L1274-L1294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CayleyHamiltonSymmetric.lean#L1274-L1294

import Mathlib
import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_76.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_RepAlg
import Definitions.hex_cc.hex_ca.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleyHamiltonSymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CayleyHamiltonSymmetric.detRep :
    ∀ {A k G : Type} [inst : CommRing A] [inst_1 : IsLocalRing A] [IsNoetherianRing A]
      [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [inst_4 : Field k] (f : A →+* k) [IsLocalHom f] [inst_6 : Group G]
      {n : ℕ} (D : UpperTheory.V.W.GDet n A G) (ρ : G →* GL (Fin n) k),
      (1 : ℕ) ≤ n →
        Function.Surjective (⇑f : A → k) →
          UpperTheory.Reformulated.B.CayleyHamiltonSymmetric.Full ρ →
            D.map f = UpperTheory.V.W.GDet.ofRep (UpperTheory.V.W.mat ρ) →
              ∃ (ρ' : G →* GL (Fin n) A),
                D = UpperTheory.V.W.GDet.ofRep (UpperTheory.V.W.mat ρ') ∧ UpperTheory.V.W.pushRep f ρ' = ρ ∧ UpperTheory.Reformulated.B.CayleyHamiltonSymmetric.Full ρ' := by sorry
