-- Prove2me | Theorems.hex_c1.hex_92.Thm_Formalism_L2_G_Model_psi_exists
-- name    : Formalism.L2.G.Model.psi_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:14:11.427916+00:00
-- url     : https://prove2.me/theorems/c1924d07-07f6-5747-b0d0-9d8da8475340
-- title:
--   Model: psi exists
-- statement:
--   The Model construction uses the psi exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideTen.lean#L96-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideTen.lean#L96-L126

import Definitions.hex_85.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideDef
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_3b.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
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
variable {Kf : Type} [Field Kf] {S : Type} [Fintype S] [DecidableEq S] {k n : ℕ}

theorem Formalism.L2.G.Model.psi_exists (V : S → Submodule Kf (MvPolynomial (Fin k × Fin n) Kf))
    (β : ∀ s, V s ≃ₗ[Kf] Module.Dual Kf (V s)) {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (b : ∀ s, Module.Basis (I s) Kf (V s)) :
    ∃ Ψ : Module.Dual Kf (tensorLat Kf Kf V) ≃ₗ[Kf] tensorLat Kf Kf V,
      ∀ (Z : ∀ s, Module.Basis (I s) Kf (V s)) (z z' : Module.Basis (∀ s, I s) Kf (tensorLat Kf Kf V)),
        (∀ i, ((z i : tensorLat Kf Kf V) : MvPolynomial (S × (Fin k × Fin n)) Kf) =
          ∏ s, blockEmb Kf s ((Z s (i s) : V s) : MvPolynomial (Fin k × Fin n) Kf)) →
        (∀ i, ((z' i : tensorLat Kf Kf V) : MvPolynomial (S × (Fin k × Fin n)) Kf) =
          ∏ s, blockEmb Kf s ((dualB (β s) (Z s) (i s) : V s) : MvPolynomial (Fin k × Fin n) Kf)) →
        ∀ j, Ψ (z.coord j) = z' j := by sorry
