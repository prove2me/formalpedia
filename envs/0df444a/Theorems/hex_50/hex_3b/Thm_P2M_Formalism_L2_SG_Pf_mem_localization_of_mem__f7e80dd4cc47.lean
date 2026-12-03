-- Prove2me | Theorems.hex_50.hex_3b.Thm_P2M_Formalism_L2_SG_Pf_mem_localization_of_mem__f7e80dd4cc47
-- name    : P2M_Formalism_L2_SG_Pf_mem_localization_of_mem__f7e80dd4cc47
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:13:18.765353+00:00
-- url     : https://prove2.me/theorems/503b68dc-3ce8-515d-89eb-a69bce39eb18
-- title:
--   P2 M Formalism L2 SG Pf mem localization of mem  f7e80dd4cc47: P2 M Formalism L2 SG Pf mem localization of mem  f7e80dd4cc47
-- statement:
--   The P2 M Formalism L2 SG Pf mem localization of mem  f7e80dd4cc47 construction uses the P2 M Formalism L2 SG Pf mem localization of mem  f7e80dd4cc47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L281-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L281-L284

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Module
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_Formalism_L2_SG_Pf_mem_localization_of_mem__f7e80dd4cc47 {P : Ideal (𝓞 E)} [P.IsPrime] {M : Submodule (𝓞 E) S.V} {x : S.V} (hx : x ∈ M) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ P M := by sorry

alias «Formalism».«L2».«SG».«Pf».«mem_localization_of_mem'» := P2M_Formalism_L2_SG_Pf_mem_localization_of_mem__f7e80dd4cc47
