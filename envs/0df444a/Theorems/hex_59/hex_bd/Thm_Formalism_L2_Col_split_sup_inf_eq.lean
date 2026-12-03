-- Prove2me | Theorems.hex_59.hex_bd.Thm_Formalism_L2_Col_split_sup_inf_eq
-- name    : Formalism.L2.Col.split_sup_inf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:31:53.18228+00:00
-- url     : https://prove2.me/theorems/59bd8e73-fff4-5eac-a5f8-e1c38a1d352d
-- title:
--   Col: split sup inf eq
-- statement:
--   The Col construction uses the split sup inf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L304-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L304-L315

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

theorem Formalism.L2.Col.split_sup_inf_eq {P : HeightOneSpectrum (𝓞 E)} (hne : conjPrime₂ P ≠ P) {N M e : Submodule (𝓞 E) (Sp E n)}
    (h1 : P.asIdeal • e ≤ N) (h2 : (conjPrime₂ P).asIdeal • e ≤ M) : (e ⊓ N) ⊔ (M ⊓ e) = e := by sorry
