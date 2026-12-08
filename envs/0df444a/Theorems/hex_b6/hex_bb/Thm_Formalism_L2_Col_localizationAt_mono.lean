-- Prove2me | Theorems.hex_b6.hex_bb.Thm_Formalism_L2_Col_localizationAt_mono
-- name    : Formalism.L2.Col.localizationAt_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:13:17.147459+00:00
-- url     : https://prove2.me/theorems/b6bb918c-8078-5bee-a020-9c2054eb4970
-- title:
--   Col: localization At mono
-- statement:
--   The Col construction uses the localization At mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnA.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnA.lean#L16-L19

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.localizationAt_mono (P : HeightOneSpectrum (𝓞 E)) {A B : Submodule (𝓞 E) (Sp E n)} (h : A ≤ B) :
    localization₂ P.asIdeal A ≤ localization₂ P.asIdeal B := by sorry
