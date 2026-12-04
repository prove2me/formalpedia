-- Prove2me | Theorems.hex_6c.hex_16.Thm_P2M_Formalism_L2_SG_Pf_VolPinAsm_P_m_eq_c62ba86e359a
-- name    : P2M_Formalism_L2_SG_Pf_VolPinAsm_P_m_eq_c62ba86e359a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:56:21.069567+00:00
-- url     : https://prove2.me/theorems/6c165311-b32a-5832-90cf-85d5c154ff04
-- title:
--   P2 M Formalism L2 SG Pf Vol Pin Asm P m eq c62ba86e359a: P2 M Formalism L2 SG Pf Vol Pin Asm P m eq c62ba86e359a
-- statement:
--   The P2 M Formalism L2 SG Pf Vol Pin Asm P m eq c62ba86e359a construction uses the P2 M Formalism L2 SG Pf Vol Pin Asm P m eq c62ba86e359a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BlkOfOfPtEntry.lean#L77-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BlkOfOfPtEntry.lean#L77-L106

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_L2_SG_Pf_VolPinAsm_P_m_eq_c62ba86e359a {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {F'' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)} {w : Point D.host.E (D.R.rS + 1)} {L U : MatR D}
    (hL : IsLoUni L) (hU : IsUpUni U) (hZu : IsUnit (Zhat F0 F'').det)
    (hZ1 : Zhat F0 F'' * sgnM D.R.rS = L * ptMat w * U) {B b : MatR D} (hBu : IsUnit B.det)
    (hab : B * ptMat w * b = ptMat w) :
    P'm F0 F'' L B = sgnM D.R.rS * (U⁻¹ * b * U) * sgnM D.R.rS := by sorry

alias «Formalism».«L2».«SG».«Pf».«VolPinAsm».«P'm_eq» := P2M_Formalism_L2_SG_Pf_VolPinAsm_P_m_eq_c62ba86e359a
