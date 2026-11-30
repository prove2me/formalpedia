-- Prove2me | Theorems.hex_99.hex_fd.Thm_GlobalTheory_AlmostEt_Inhab_towerAlg_eq_iSup
-- name    : GlobalTheory.AlmostEt.Inhab.towerAlg_eq_iSup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:38:27.400246+00:00
-- url     : https://prove2.me/theorems/99fdb278-ae72-5ad9-b5d5-2c5c05aa86fd
-- title:
--   Inhab: tower Alg eq i Sup
-- statement:
--   The Inhab construction uses the tower Alg eq i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L206-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L206-L213

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.AlmostEt.Inhab.towerAlg_eq_iSup (T : Tower p Ω) : towerAlg T = ⨆ n, levelAlg T n := by sorry
