-- Prove2me | Theorems.hex_58.hex_3f.Thm_Formalism_L2_SG_Pf_LatDict_loc_iff
-- name    : Formalism.L2.SG.Pf.LatDict.loc_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:03:16.705421+00:00
-- url     : https://prove2.me/theorems/583f7ceb-c001-56e1-8092-1edbefc69ccd
-- title:
--   Lat Dict: loc iff
-- statement:
--   The Lat Dict construction uses the loc iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LatDict.lean#L805-L816
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LatDict.lean#L805-L816

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_92.hex_04.Thm_Formalism_MainNotions_BridgeLemma_loc_iff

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

theorem Formalism.L2.SG.Pf.LatDict.loc_iff (p : Ideal (𝓞 D.host.E)) (M : Submodule (𝓞 D.host.E) (VS D).V)
    (N : Submodule (𝓞 X.B.I.E) (Fin X.B.I.n → X.B.I.E)) (hMN : ∀ y, y ∈ M ↔ X.crd y ∈ N) (y : (VS D).V) :
    y ∈ Formalism.HermitianLatticesTheory.loc (K := D.host.E) p M ↔ X.crd y ∈ Formalism.HermitianLatticesTheory.loc (K := X.B.I.E) (p.comap (ιO X)) N := by sorry
