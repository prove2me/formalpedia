-- Prove2me | Theorems.hex_9d.hex_99.Thm_Formalism_L2_Col_hp_basePi_one
-- name    : Formalism.L2.Col.hp_basePi_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:17:09.60518+00:00
-- url     : https://prove2.me/theorems/9d994e8b-e598-5aa0-b7ea-3779d3b3a1c5
-- title:
--   Col: hp base Pi one
-- statement:
--   The Col construction uses the hp base Pi one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LevPackPSameCar.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LevPackPSameCar.lean#L15-L17

import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_Columns_LevPackPSameCar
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Col.hp_basePi_one (E : Type) [Field E] [NumberField E] [StarRing E] : BasePi (∅ : Finset (Pl E)) (1 : 𝓞 E) := by sorry
