-- Prove2me | Theorems.hex_74.hex_c3.Thm_GlobalTheory_T_levelHalf_le_conj_place_of_not_le
-- name    : GlobalTheory.T.levelHalf_le_conj_place_of_not_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:56:51.342135+00:00
-- url     : https://prove2.me/theorems/74c399bb-11a1-59f5-9512-97771397e7df
-- title:
--   T: level Half le conj place of not le
-- statement:
--   The T construction uses the level Half le conj place of not le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelHalfLeConjPlaceOfNotLeStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelHalfLeConjPlaceOfNotLeStatement.lean#L17-L18

import Mathlib
import Definitions.hex_26.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelHalfLeConjPlaceOfNotLe
import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_35.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelHalfLeConjPlaceOfNotLeStatement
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
open GlobalTheory.LevelSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levelHalf_le_conj_place_of_not_le : ∀ (D : D7) (H : Geo.Tor.Host D.host.E) (l₂ : Geo.Tor.Level H) (Q : Formalism.L2.DIV.Pl D.host.E), ((l₂.M : ℕ) : 𝓞 D.host.E) ∈ Q.asIdeal → ¬ l₂.Mb ≤ Q.asIdeal → l₂.Mb ≤ (Formalism.L2.DIV.conjPl Q).asIdeal := by sorry
