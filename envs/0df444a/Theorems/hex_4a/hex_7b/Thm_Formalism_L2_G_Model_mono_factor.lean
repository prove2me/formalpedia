-- Prove2me | Theorems.hex_4a.hex_7b.Thm_Formalism_L2_G_Model_mono_factor
-- name    : Formalism.L2.G.Model.mono_factor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:40:32.312868+00:00
-- url     : https://prove2.me/theorems/4a7bcedd-0f8d-4ef9-9079-0f247e33d6e1
-- title:
--   Model: mono factor
-- statement:
--   The Model construction uses the mono factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L225-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L225-L231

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

theorem Formalism.L2.G.Model.mono_factor (R : Type) [CommRing R] {k : ℕ} (μ : S × Fin k →₀ ℕ) :
    (monomial μ (1 : R)) = ∏ s, embS R s (monomial (partS μ s) 1) := by sorry
