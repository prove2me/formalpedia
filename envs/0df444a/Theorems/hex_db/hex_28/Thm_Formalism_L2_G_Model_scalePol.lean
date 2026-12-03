-- Prove2me | Theorems.hex_db.hex_28.Thm_Formalism_L2_G_Model_scalePol
-- name    : Formalism.L2.G.Model.scalePol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:14.165231+00:00
-- url     : https://prove2.me/theorems/db280662-3b96-594e-9373-adf22d655a4b
-- title:
--   Model: scale Pol
-- statement:
--   The Model construction uses the scale Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L245-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L245-L260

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

theorem Formalism.L2.G.Model.scalePol {R : Type} [CommRing R] {k : ℕ} {d : S → ℕ} (Q : S → MvPolynomial (S × Fin k) R)
    (F : MvPolynomial (S × Fin k) R) (hF : F ∈ Pol R k d) :
    aeval (fun v : S × Fin k => Q v.1 * X v) F = (∏ s, Q s ^ d s) * F := by sorry
