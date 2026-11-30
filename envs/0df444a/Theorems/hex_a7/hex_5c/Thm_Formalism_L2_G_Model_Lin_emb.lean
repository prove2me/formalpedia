-- Prove2me | Theorems.hex_a7.hex_5c.Thm_Formalism_L2_G_Model_Lin_emb
-- name    : Formalism.L2.G.Model.Lin_emb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:47:07.173053+00:00
-- url     : https://prove2.me/theorems/a75c1f25-2c90-4169-86c5-e33643222982
-- title:
--   Model: Lin emb
-- statement:
--   The Model construction uses the Lin emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L135-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L135-L142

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

theorem Formalism.L2.G.Model.Lin_emb {R : Type} [CommRing R] {k : ℕ} (N : S → Matrix (Fin k) (Fin k) R) (s : S)
    (P : MvPolynomial (Fin k) R) : Lin N (embS R s P) = embS R s (lin (N s) P) := by sorry
