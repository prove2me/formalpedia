-- Prove2me | Theorems.hex_a0.hex_ed.Thm_UpperTheory_V_Sd_Wc_finProj
-- name    : UpperTheory.V.Sd.Wc.finProj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T17:03:29.774636+00:00
-- url     : https://prove2.me/theorems/a0ed49c6-43aa-58a4-a809-9ee18e811e39
-- title:
--   Wc: fin Proj
-- statement:
--   The Wc construction uses the fin Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CompactBoxLattices/FinProj.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CompactBoxLattices/FinProj.lean#L109-L113

import Definitions.hex_b6.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_Unitarize
import Definitions.hex_93.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_FinCompR
import Definitions.hex_42.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_FinProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V.Af

theorem UpperTheory.V.Sd.Wc.finProj :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Sd.Wc.FinProj := by sorry
