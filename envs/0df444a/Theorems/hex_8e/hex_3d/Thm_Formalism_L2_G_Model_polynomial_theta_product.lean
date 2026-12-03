-- Prove2me | Theorems.hex_8e.hex_3d.Thm_Formalism_L2_G_Model_polynomial_theta_product
-- name    : Formalism.L2.G.Model.polynomial_theta_product
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:17:57.371055+00:00
-- url     : https://prove2.me/theorems/8e3ddb57-119c-5b6d-aaca-f531ab70be52
-- title:
--   Model: polynomial theta product
-- statement:
--   The Model construction uses the polynomial theta product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L314-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L314-L324

import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.L2.G.Model.polynomial_theta_product (R : Type) [CommRing R] [IsDomain R] (m : ℕ) (hm : 1 ≤ m) (vec : S → Bool) (d : S → ℕ)
    (F : MvPolynomial (S × Fin (m + 1)) R) (hF : F ∈ Pol R (m + 1) d) :
    Ps0 R m vec (Th0 R m vec F) = (∏ s, (embS R s (qf R m (vec s))) ^ d s) * F := by sorry
