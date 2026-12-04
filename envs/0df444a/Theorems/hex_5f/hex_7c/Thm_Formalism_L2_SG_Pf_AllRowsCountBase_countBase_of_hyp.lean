-- Prove2me | Theorems.hex_5f.hex_7c.Thm_Formalism_L2_SG_Pf_AllRowsCountBase_countBase_of_hyp
-- name    : Formalism.L2.SG.Pf.AllRowsCountBase.countBase_of_hyp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:16:53.714484+00:00
-- url     : https://prove2.me/theorems/5f7c74b5-31ff-5aa4-a040-45652530e185
-- title:
--   All Rows Count Base: count Base of hyp
-- statement:
--   The All Rows Count Base construction uses the count Base of hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsCountBase.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsCountBase.lean#L71-L82

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsCountBase
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsCountBase
open Finset Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.AllRowsCountBase.countBase_of_hyp (hT : AutTie D X.B X.pl) {L : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT : ℝ} {n0 : ℕ}
    {A C cb7 : ℝ} (hC : 0 ≤ C) (hcb : 0 < cb7) (hA : 2 * Cg ≤ A) (hn0 : (n0 : ℝ) ≤ D.R.k) (hCl2 : 2 ≤ Cl)
    (hCl3 : 2 * C ≤ Cl) (hll : Real.log L.sc.L ≤ cb7 * D.R.k) (hh : AdmissibleBoundsFromSource.hyp D L C0 C' Cl Cg cb Cu cT CT) :
    CountBase X n0 A C cb7 := by sorry
