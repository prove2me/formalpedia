-- Prove2me | Theorems.hex_6e.hex_26.Thm_GlobalTheory_IwaCell_tD_neg
-- name    : GlobalTheory.IwaCell.tD_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:40:08.125242+00:00
-- url     : https://prove2.me/theorems/6e26a96b-43d9-5eb8-8661-03e7870d11b8
-- title:
--   Iwa Cell: t D neg
-- statement:
--   The Iwa Cell construction uses the t D neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnipMulMemCell.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnipMulMemCell.lean#L46-L47

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipMulMemCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.IwaCell
variable {k : Type} [Field k] {m : ℕ}
variable [ValuativeRel k]
variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IwaCell.tD_neg (ϖ : kˣ) (a : Fin m → ℤ) : tD ϖ (-a) = (tD ϖ a)⁻¹ := by sorry
