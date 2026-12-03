-- Prove2me | Theorems.hex_9a.hex_58.Thm_Formalism_L2_SG_Pf_localization_mono
-- name    : Formalism.L2.SG.Pf.localization_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:27.231+00:00
-- url     : https://prove2.me/theorems/9a58effd-841c-5afa-b1c7-5b8076be86c3
-- title:
--   Pf: localization mono
-- statement:
--   The Pf construction uses the localization mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L286-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L286-L289

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Theorems.hex_fe.hex_5d.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_localization_mono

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

theorem Formalism.L2.SG.Pf.localization_mono {P : Ideal (𝓞 E)} [P.IsPrime] {M N : Submodule (𝓞 E) S.V} (hMN : M ≤ N) {x : S.V}
    (hx : x ∈ Formalism.HermitianLatticesTheory.localization₂ P M) : x ∈ Formalism.HermitianLatticesTheory.localization₂ P N := by sorry
