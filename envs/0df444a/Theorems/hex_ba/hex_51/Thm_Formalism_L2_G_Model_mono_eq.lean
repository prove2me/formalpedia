-- Prove2me | Theorems.hex_ba.hex_51.Thm_Formalism_L2_G_Model_mono_eq
-- name    : Formalism.L2.G.Model.mono_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:46:51.438924+00:00
-- url     : https://prove2.me/theorems/ba515fc9-d709-50a0-973e-5e0d940929ba
-- title:
--   Model: mono eq
-- statement:
--   The Model construction uses the mono eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L26-L30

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

theorem Formalism.L2.G.Model.mono_eq {R : Type} [CommRing R] {σ : Type} [Fintype σ] (μ : σ →₀ ℕ) :
    (monomial μ (1 : R)) = ∏ v, X v ^ μ v := by sorry
