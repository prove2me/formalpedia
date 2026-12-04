-- Prove2me | Theorems.hex_65.hex_11.Thm_P2M_Formalism_L2_SG_Pf_LatDict__O_coe_cde5d66f087c
-- name    : P2M_Formalism_L2_SG_Pf_LatDict__O_coe_cde5d66f087c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:48:53.083382+00:00
-- url     : https://prove2.me/theorems/6511afe2-8671-52e2-9204-08b4ca76af08
-- title:
--   P2 M Formalism L2 SG Pf Lat Dict  O coe cde5d66f087c: P2 M Formalism L2 SG Pf Lat Dict  O coe cde5d66f087c
-- statement:
--   The P2 M Formalism L2 SG Pf Lat Dict  O coe cde5d66f087c construction uses the P2 M Formalism L2 SG Pf Lat Dict  O coe cde5d66f087c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LatDict.lean#L751-L752
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LatDict.lean#L751-L752

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_LatDict__O_coe_cde5d66f087c (a : 𝓞 X.B.I.E) : ((ιO X a : 𝓞 D.host.E) : D.host.E) = X.ιE (a : X.B.I.E) := by sorry

alias «Formalism».«L2».«SG».«Pf».«LatDict».«ιO_coe» := P2M_Formalism_L2_SG_Pf_LatDict__O_coe_cde5d66f087c
