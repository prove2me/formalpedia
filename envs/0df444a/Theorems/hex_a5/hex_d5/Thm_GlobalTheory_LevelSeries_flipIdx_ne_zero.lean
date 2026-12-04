-- Prove2me | Theorems.hex_a5.hex_d5.Thm_GlobalTheory_LevelSeries_flipIdx_ne_zero
-- name    : GlobalTheory.LevelSeries.flipIdx_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:41:31.969538+00:00
-- url     : https://prove2.me/theorems/a5d54329-331f-5398-ae6d-34c6f858e74b
-- title:
--   Level Series: flip Idx ne zero
-- statement:
--   The Level Series construction uses the flip Idx ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlipIdxNeZero.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlipIdxNeZero.lean#L20-L27

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.LevelSeries

theorem GlobalTheory.LevelSeries.flipIdx_ne_zero {D : D7} (V W : HSp D) (T : Finset (Formalism.L2.DIV.Pl D.host.E)) {m : ℕ} (hm : m ≠ 0) :
    flipIdx V W T m ≠ 0 := by sorry
