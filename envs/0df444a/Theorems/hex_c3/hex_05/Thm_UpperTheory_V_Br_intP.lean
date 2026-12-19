-- Prove2me | Theorems.hex_c3.hex_05.Thm_UpperTheory_V_Br_intP
-- name    : UpperTheory.V.Br.intP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:22:45.308591+00:00
-- url     : https://prove2.me/theorems/c305d5ab-e198-5f1f-87b5-49e73f26af50
-- title:
--   Br: int P
-- statement:
--   The Br construction uses the int P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/Imports.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/Imports.lean#L8-L29

import Definitions.hex_4c.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CqStmt
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Slopes
import Definitions.hex_b7.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_LocCompC
import Definitions.hex_0c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatLoc
import Definitions.hex_f4.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_Imports
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_77.hex_6b.Thm_Formalism_InvariantFactorPaths_PW_Top_intP
import Theorems.hex_21.hex_43.Thm_PI_LocLatEq_W_intP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af

theorem UpperTheory.V.Br.intP :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Br.IntP := by sorry
