-- Prove2me | Theorems.hex_90.hex_19.Thm_Formalism_L2_G_Model_map_theta
-- name    : Formalism.L2.G.Model.map_theta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:16:00.265171+00:00
-- url     : https://prove2.me/theorems/90193a26-c151-515e-b9aa-c5d4c0eafff0
-- title:
--   Model: map theta
-- statement:
--   The Model construction uses the map theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L101-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L101-L107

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

theorem Formalism.L2.G.Model.map_theta {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (m : ℕ) (vec : Bool)
    (P : MvPolynomial (Fin (m + 1)) R) : map f (theta R m vec P) = theta R' m vec (map f P) := by sorry
