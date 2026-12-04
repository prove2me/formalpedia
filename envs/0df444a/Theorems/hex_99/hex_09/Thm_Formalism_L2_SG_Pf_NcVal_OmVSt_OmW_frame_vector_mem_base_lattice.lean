-- Prove2me | Theorems.hex_99.hex_09.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_frame_vector_mem_base_lattice
-- name    : Formalism.L2.SG.Pf.NcVal.OmVSt.OmW.frame_vector_mem_base_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:09:19.75031+00:00
-- url     : https://prove2.me/theorems/99092464-7edb-5348-ba9d-a705f5749a78
-- title:
--   Om W: frame vector mem base lattice
-- statement:
--   The Om W construction uses the frame vector mem base lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/FrameVectorMemBaseLattice.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/FrameVectorMemBaseLattice.lean#L21-L23

import Mathlib
import Definitions.hex_83.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_HRSmulERight
import Definitions.hex_8b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FrameVectorMemBaseLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.NcVal.OmVSt.OmW.frame_vector_mem_base_lattice : X.zu u' ∈ (VS D).L0 := by sorry
