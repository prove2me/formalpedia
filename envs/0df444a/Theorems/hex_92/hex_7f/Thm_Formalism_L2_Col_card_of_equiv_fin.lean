-- Prove2me | Theorems.hex_92.hex_7f.Thm_Formalism_L2_Col_card_of_equiv_fin
-- name    : Formalism.L2.Col.card_of_equiv_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:32:16.700312+00:00
-- url     : https://prove2.me/theorems/927fe2d0-560e-5deb-9fc1-9d6f051987f9
-- title:
--   Col: card of equiv fin
-- statement:
--   The Col construction uses the card of equiv fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L347-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L347-L350

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.card_of_equiv_fin {A : Type} [AddCommGroup A] [Module (𝓞 E) A] {Q : Ideal (𝓞 E)} {i : ℕ}
    (h : Nonempty (A ≃ₗ[𝓞 E] (Fin i → 𝓞 E ⧸ Q))) : Nat.card A = Nat.card (𝓞 E ⧸ Q) ^ i := by sorry
