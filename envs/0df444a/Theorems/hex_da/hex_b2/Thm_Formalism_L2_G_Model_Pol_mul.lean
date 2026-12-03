-- Prove2me | Theorems.hex_da.hex_b2.Thm_Formalism_L2_G_Model_Pol_mul
-- name    : Formalism.L2.G.Model.Pol_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:28:45.791154+00:00
-- url     : https://prove2.me/theorems/dab2f411-18ee-5de3-8a91-580cfca9a2bd
-- title:
--   Model: Pol mul
-- statement:
--   The Model construction uses the Pol mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L174-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L174-L183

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

theorem Formalism.L2.G.Model.Pol_mul {R : Type} [CommRing R] {k : ℕ} {a b : S → ℕ} {P Q : MvPolynomial (S × Fin k) R}
    (hP : P ∈ Pol R k a) (hQ : Q ∈ Pol R k b) : P * Q ∈ Pol R k (a + b) := by sorry
