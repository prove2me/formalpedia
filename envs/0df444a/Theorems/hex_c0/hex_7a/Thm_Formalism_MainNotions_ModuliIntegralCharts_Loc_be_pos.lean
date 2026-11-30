-- Prove2me | Theorems.hex_c0.hex_7a.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_be_pos
-- name    : Formalism.MainNotions.ModuliIntegralCharts.Loc.be_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:39:49.195601+00:00
-- url     : https://prove2.me/theorems/c07a27a9-aba6-4448-bd9e-91eae01df315
-- title:
--   Loc: be pos
-- statement:
--   The Loc construction uses the be pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ModuliIntegralCharts.lean#L288-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ModuliIntegralCharts.lean#L288-L292

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
open Formalism.BasicNotions NumberField
attribute [instance] CF.fld CF.ultra CF.ac CF.cpl CF.ch0
attribute [instance] Loc.ylAdd Loc.ylMod Loc.ylFree Loc.ylFin Loc.secAdd Loc.atAdd Loc.atFin Loc.thGrp Loc.snAdd
  Loc.snMod Loc.jAdd Loc.jMod Loc.lgAdd
  Loc.lbAdd Loc.ltAdd Loc.tpAdd Loc.omAdd Loc.omMod
variable {D : Formalism.BasicNotions.D7}
open Formalism.MainNotions.ModuliIntegralCharts.Loc
variable {r j p : ℕ} (L : Loc D r j p)

theorem Formalism.MainNotions.ModuliIntegralCharts.Loc.be_pos {Z : L.Mdl} (y : L.Pt Z) (a : L.Ylat y) (ha : a ≠ 0) : 0 < L.be y a a := by sorry
