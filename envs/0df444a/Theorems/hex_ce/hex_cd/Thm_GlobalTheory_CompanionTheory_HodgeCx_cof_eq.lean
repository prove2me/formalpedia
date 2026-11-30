-- Prove2me | Theorems.hex_ce.hex_cd.Thm_GlobalTheory_CompanionTheory_HodgeCx_cof_eq
-- name    : GlobalTheory.CompanionTheory.HodgeCx.cof_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:01:58.391899+00:00
-- url     : https://prove2.me/theorems/cecd1764-5979-46b3-8699-2cd97afd1d36
-- title:
--   Hodge Cx: cof eq
-- statement:
--   The Hodge Cx construction uses the cof eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DnCompDn.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DnCompDn.lean#L58-L59

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_16.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DnCompDn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgeCx
variable {R : Type} [CommRing R] {C D : Type} [Category.{0} C] [Category.{0} D]
variable (F : C ⥤ CommAlgCat.{0} R)

theorem GlobalTheory.CompanionTheory.HodgeCx.cof_eq (n : ℕ) (i : Fin (n + 2)) :
    cof F n i = act F (Fin.succAboveOrderEmb i).toOrderHom := by sorry
