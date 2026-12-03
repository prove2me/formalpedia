-- Prove2me | Theorems.hex_64.hex_69.Thm_Formalism_L2_Col_prime_le_of_dvd_card
-- name    : Formalism.L2.Col.prime_le_of_dvd_card
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:46:03.804654+00:00
-- url     : https://prove2.me/theorems/6469deff-bfea-5e44-be75-17f1c31555c0
-- title:
--   Col: prime le of dvd card
-- statement:
--   The Col construction uses the prime le of dvd card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L375-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L375-L388

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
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
open Module
variable {O E V : Type} [CommRing O] [Field E] [NumberField E] [Algebra O E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module O V] [IsScalarTower O E V]

theorem Formalism.L2.Col.prime_le_of_dvd_card (Γ : Subgroup (V ≃ₗ[E] V)) [Finite Γ] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card Γ) : p ≤ finrank ℚ E * finrank E V + 1 := by sorry
