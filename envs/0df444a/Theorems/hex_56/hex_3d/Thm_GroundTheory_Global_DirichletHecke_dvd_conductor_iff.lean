-- Prove2me | Theorems.hex_56.hex_3d.Thm_GroundTheory_Global_DirichletHecke_dvd_conductor_iff
-- name    : GroundTheory.Global.DirichletHecke.dvd_conductor_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:44:22.401005+00:00
-- url     : https://prove2.me/theorems/563dfc71-8f36-5a51-a66b-1f8492acab92
-- title:
--   Dirichlet Hecke: dvd conductor iff
-- statement:
--   The Dirichlet Hecke construction uses the dvd conductor iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L287-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L287-L289

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Theorems.hex_c3.hex_69.Thm_GroundTheory_Global_IdeleGroup_dvd_conductor_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.DirichletHecke.dvd_conductor_iff (hχ : χ.IsPrimitive) (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal ∣ (heckeCharacter χ).conductor ↔ prime v ∣ N := by sorry
