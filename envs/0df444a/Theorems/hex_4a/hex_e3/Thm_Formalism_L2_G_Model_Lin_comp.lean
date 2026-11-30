-- Prove2me | Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
-- name    : Formalism.L2.G.Model.Lin_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:36:21.827282+00:00
-- url     : https://prove2.me/theorems/4ae32819-6036-471b-be88-d8579d6f2e1a
-- title:
--   Model: Lin comp
-- statement:
--   The Model construction uses the Lin comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L144-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L144-L154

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

theorem Formalism.L2.G.Model.Lin_comp {R : Type} [CommRing R] {k : ℕ} (M N : S → Matrix (Fin k) (Fin k) R)
    (P : MvPolynomial (S × Fin k) R) : Lin M (Lin N P) = Lin (fun s => N s * M s) P := by sorry
