-- Prove2me | Theorems.hex_d0.hex_30.Thm_Formalism_L2_Col_relIndex_of_sup_eq
-- name    : Formalism.L2.Col.relIndex_of_sup_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:31:52.197136+00:00
-- url     : https://prove2.me/theorems/d030ddb7-3dea-56da-9303-ce791ca3a9aa
-- title:
--   Col: rel Index of sup eq
-- statement:
--   The Col construction uses the rel Index of sup eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L317-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L317-L327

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

theorem Formalism.L2.Col.relIndex_of_sup_eq {G : Type} [AddCommGroup G] {M e N : AddSubgroup G} (h : (e ⊓ N) ⊔ (M ⊓ e) = e) :
    M.relIndex e = (M ⊓ N).relIndex (e ⊓ N) := by sorry
