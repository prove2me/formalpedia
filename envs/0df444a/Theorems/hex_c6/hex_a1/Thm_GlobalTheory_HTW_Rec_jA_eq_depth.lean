-- Prove2me | Theorems.hex_c6.hex_a1.Thm_GlobalTheory_HTW_Rec_jA_eq_depth
-- name    : GlobalTheory.HTW.Rec.jA_eq_depth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:54:29.889637+00:00
-- url     : https://prove2.me/theorems/c6a18029-ea86-5ca9-a90a-f40468127d14
-- title:
--   Rec: j A eq depth
-- statement:
--   The Rec construction uses the j A eq depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClusterDepthAtPrimeEqLeastPowerDepth.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClusterDepthAtPrimeEqLeastPowerDepth.lean#L10-L25

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_98.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClusterDepthAtPrimeEqLeastPowerDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec

theorem GlobalTheory.HTW.Rec.jA_eq_depth : ∀ {D : D7} (L : SizeData₂ D) (l : ℕ), 11 ≤ l → (l : ℝ) < LevelStarExponents.lA L → jA L l = depth L l := by sorry
