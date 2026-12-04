-- Prove2me | Theorems.hex_bb.hex_09.Thm_P2M_Formalism_L2_SG_Pf_WuBL_trG_closedEmb__ef318f931d41
-- name    : P2M_Formalism_L2_SG_Pf_WuBL_trG_closedEmb__ef318f931d41
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:53:51.851544+00:00
-- url     : https://prove2.me/theorems/bb092089-c7d9-53d5-bc12-8f9102a78a4d
-- title:
--   P2 M Formalism L2 SG Pf Wu BL tr G closed Emb  ef318f931d41: P2 M Formalism L2 SG Pf Wu BL tr G closed Emb  ef318f931d41
-- statement:
--   The P2 M Formalism L2 SG Pf Wu BL tr G closed Emb  ef318f931d41 construction uses the P2 M Formalism L2 SG Pf Wu BL tr G closed Emb  ef318f931d41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBesselLoc.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBesselLoc.lean#L13-L17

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

theorem P2M_Formalism_L2_SG_Pf_WuBL_trG_closedEmb__ef318f931d41 {k r n : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) {Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ}
    {Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} (h2 : Q * Qi = 1) :
    Topology.IsClosedEmbedding (fun γ : Formalism.REAL.UJ ε => (Matrix.of.symm (Formalism.L2.SG.RealObj.trG Q Qi γ) : Formalism.QuantumDeterminants.Mt k r)) := by sorry

alias «Formalism».«L2».«SG».«Pf».«WuBL».«trG_closedEmb'» := P2M_Formalism_L2_SG_Pf_WuBL_trG_closedEmb__ef318f931d41
