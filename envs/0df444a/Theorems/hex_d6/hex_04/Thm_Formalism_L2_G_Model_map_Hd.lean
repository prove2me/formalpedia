-- Prove2me | Theorems.hex_d6.hex_04.Thm_Formalism_L2_G_Model_map_Hd
-- name    : Formalism.L2.G.Model.map_Hd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:30:57.683279+00:00
-- url     : https://prove2.me/theorems/d6045e1c-fe54-485d-9867-14e40948f191
-- title:
--   Model: map Hd
-- statement:
--   The Model construction uses the map Hd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L109-L112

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

theorem Formalism.L2.G.Model.map_Hd {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {k d : ℕ}
    (P : MvPolynomial (Fin k) R) (hP : P ∈ Hd R k d) : map f P ∈ Hd R' k d := by sorry
