-- Prove2me | Theorems.hex_64.hex_ec.Thm_UpperTheory_V_Br_hermEx
-- name    : UpperTheory.V.Br.hermEx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T19:18:37.202129+00:00
-- url     : https://prove2.me/theorems/64ec0bf1-133d-5ac5-bcbc-95fec2293bff
-- title:
--   Br: herm Ex
-- statement:
--   The Br construction uses the herm Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/AutNew.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/AutNew.lean#L11-L15

import Definitions.hex_ec.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_RepEig
import Definitions.hex_c3.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_RepNewAE
import Definitions.hex_0a.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CharpolySmul
import Definitions.hex_99.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_IsHermOfInner
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_ExistsZalgOfCenterU
import Definitions.hex_8a.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_AutNew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af
open GroundTheory.Automorphic

theorem UpperTheory.V.Br.hermEx : Gk.HermEx := by sorry
