-- Prove2me | Theorems.hex_79.hex_4c.Thm_GroundTheory_Global_DirichletHecke_dvd_conductor_of_dvd
-- name    : GroundTheory.Global.DirichletHecke.dvd_conductor_of_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:44:27.875485+00:00
-- url     : https://prove2.me/theorems/794ca080-b5a3-51f3-a610-798da4811a8f
-- title:
--   Dirichlet Hecke: dvd conductor of dvd
-- statement:
--   The Dirichlet Hecke construction uses the dvd conductor of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L258-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L258-L285

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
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

theorem GroundTheory.Global.DirichletHecke.dvd_conductor_of_dvd (hχ : χ.IsPrimitive) {v : HeightOneSpectrum (𝓞 ℚ)} (hv : prime v ∣ N) :
    v.asIdeal ∣ (heckeCharacter χ).conductor := by sorry
