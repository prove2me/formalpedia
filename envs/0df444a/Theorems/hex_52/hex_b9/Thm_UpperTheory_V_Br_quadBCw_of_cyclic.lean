-- Prove2me | Theorems.hex_52.hex_b9.Thm_UpperTheory_V_Br_quadBCw_of_cyclic
-- name    : UpperTheory.V.Br.quadBCw_of_cyclic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:33:15.515077+00:00
-- url     : https://prove2.me/theorems/52b94a2a-3e15-5d8f-8278-aa4868d9bf75
-- title:
--   Br: quad BCw of cyclic
-- statement:
--   The Br construction uses the quad BCw of cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/QuadBC.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/QuadBC.lean#L8-L16

import Definitions.hex_02.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_NormQuad
import Definitions.hex_63.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_SelfIso
import Definitions.hex_e6.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_WeakEx
import Definitions.hex_34.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_SplitOf
import Definitions.hex_5b.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_QuadBC
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published

theorem UpperTheory.V.Br.quadBCw_of_cyclic (hN : GlobalTheory.Mem.LiteralAutomorphy.LitN) (smo : StrongMultOneReal) (cyc : CyclicBaseChange) (hC : ExC) (hR : ExR) :
    UpperTheory.V.Br.QuadBCw := by sorry
