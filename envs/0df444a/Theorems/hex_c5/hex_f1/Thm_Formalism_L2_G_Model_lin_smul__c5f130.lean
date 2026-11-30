-- Prove2me | Theorems.hex_c5.hex_f1.Thm_Formalism_L2_G_Model_lin_smul__c5f130
-- name    : Formalism.L2.G.Model.lin_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:16:13.547379+00:00
-- url     : https://prove2.me/theorems/c5f13030-79ba-5842-9547-4aba970dd074
-- title:
--   Model: lin smul
-- statement:
--   The Model construction uses the lin smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L46-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L46-L65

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

theorem Formalism.L2.G.Model.lin_smul {R : Type} [CommRing R] {k d : ℕ} (a : R) (M : Matrix (Fin k) (Fin k) R)
    (P : MvPolynomial (Fin k) R) (hP : P ∈ Hd R k d) : lin (a • M) P = a ^ d • lin M P := by sorry
