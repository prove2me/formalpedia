-- Prove2me | Theorems.hex_cf.hex_4f.Thm_UpperTheory_V_Br_eigOf
-- name    : UpperTheory.V.Br.eigOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:48:45.545692+00:00
-- url     : https://prove2.me/theorems/cf4fd51e-c645-55cc-806f-d52ab59badf8
-- title:
--   Br: eig Of
-- statement:
--   The Br construction uses the eig Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/NormSpan.lean#L75-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/NormSpan.lean#L75-L113

import Definitions.hex_90.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_RnStmt
import Definitions.hex_8c.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_UOfSat
import Definitions.hex_f8.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_Places
import Definitions.hex_95.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CharVal
import Definitions.hex_e1.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_LiftExp
import Definitions.hex_c4.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ExistsIdele
import Definitions.hex_dc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolLin
import Definitions.hex_fb.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ExpUnique
import Definitions.hex_86.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_NormSpan
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Nf UpperTheory.V.Sd Matrix
open GlobalTheory.CuspRep (finId locGL finGL)

theorem UpperTheory.V.Br.eigOf :
    UpperTheory.V.Br.EigOf := by sorry
