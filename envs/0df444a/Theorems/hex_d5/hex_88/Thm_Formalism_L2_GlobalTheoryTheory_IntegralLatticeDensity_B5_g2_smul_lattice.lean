-- Prove2me | Theorems.hex_d5.hex_88.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_g2_smul_lattice
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.g2_smul_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:47:00.506884+00:00
-- url     : https://prove2.me/theorems/d5883bbd-7e63-5d73-841f-60400ddd1753
-- title:
--   B5: g2 smul lattice
-- statement:
--   The B5 construction uses the g2 smul lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/BrExistsSqInv.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/BrExistsSqInv.lean#L14-L15

import Definitions.hex_36.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Bridge
import Definitions.hex_83.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Homothety
import Definitions.hex_41.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_BrExistsSqInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive LinkPer KroneckerLimit DedekindFactor)
open Formalism.MainNotions.TaylorLogMetric (lamConj lamOf embT meanLogOm DataIn tor0 IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice per22 logOmVal)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.g2_smul_lattice (Λ : AddSubgroup ℂ) (c : ℂ) (hc : c ≠ 0) : g2 (c • Λ) = (c ^ 4)⁻¹ * g2 Λ := by sorry
