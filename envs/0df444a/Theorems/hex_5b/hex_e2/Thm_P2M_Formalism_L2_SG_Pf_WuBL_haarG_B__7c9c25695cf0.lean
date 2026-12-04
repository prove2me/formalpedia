-- Prove2me | Theorems.hex_5b.hex_e2.Thm_P2M_Formalism_L2_SG_Pf_WuBL_haarG_B__7c9c25695cf0
-- name    : P2M_Formalism_L2_SG_Pf_WuBL_haarG_B__7c9c25695cf0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:19.411738+00:00
-- url     : https://prove2.me/theorems/5be2d468-6805-59a1-b12d-fe6fb889123a
-- title:
--   P2 M Formalism L2 SG Pf Wu BL haar G B  7c9c25695cf0: P2 M Formalism L2 SG Pf Wu BL haar G B  7c9c25695cf0
-- statement:
--   The P2 M Formalism L2 SG Pf Wu BL haar G B  7c9c25695cf0 construction uses the P2 M Formalism L2 SG Pf Wu BL haar G B  7c9c25695cf0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBesselLoc.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBesselLoc.lean#L19-L31

import Mathlib
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuBL

theorem P2M_Formalism_L2_SG_Pf_WuBL_haarG_B__7c9c25695cf0 {k r n : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) {Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ}
    {Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} (h2 : Q * Qi = 1) (hg : Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.QuantumDeterminants.Hpk k r) :
    Formalism.FourierDecayAlt.B.IsHaarOn (Formalism.FourierDecayAlt.B.GV k r)
      ((Formalism.REAL.muG ε).map (fun γ => (Matrix.of.symm (Formalism.L2.SG.RealObj.trG Q Qi γ) : Formalism.QuantumDeterminants.Mt k r))) := by sorry

alias «Formalism».«L2».«SG».«Pf».«WuBL».«haarG_B'» := P2M_Formalism_L2_SG_Pf_WuBL_haarG_B__7c9c25695cf0
