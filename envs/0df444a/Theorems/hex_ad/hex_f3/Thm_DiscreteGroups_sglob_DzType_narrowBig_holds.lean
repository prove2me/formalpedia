-- Prove2me | Theorems.hex_ad.hex_f3.Thm_DiscreteGroups_sglob_DzType_narrowBig_holds
-- name    : DiscreteGroups.sglob.DzType.narrowBig_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:47.328921+00:00
-- url     : https://prove2.me/theorems/adf3ae38-89eb-51f3-9801-8f3329dc95c0
-- title:
--   Dz Type: narrow Big holds
-- statement:
--   The Dz Type construction uses the narrow Big holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/NarrowBigHolds.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/NarrowBigHolds.lean#L32-L36

import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_7c.hex_25.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLCusp
import Definitions.hex_57.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLDepth
import Definitions.hex_c7.hex_f6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLTame
import Definitions.hex_5f.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_EqTraceSmulOfFinrankOne
import Definitions.hex_07.hex_20.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinFinal
import Definitions.hex_e3.hex_9d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigMain
import Definitions.hex_8f.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKondo
import Definitions.hex_24.hex_c7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFinPair
import Definitions.hex_4d.hex_0b.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsEqMulShiftToCircle
import Definitions.hex_b1.hex_13.Def_Development_DiscreteGroups_GlobalIrreducibility_FixedNeBotOfEquiv
import Definitions.hex_02.hex_8d.Def_Development_DiscreteGroups_GlobalIrreducibility_PhiTilde
import Definitions.hex_7e.hex_d1.Def_Development_DiscreteGroups_GlobalIrreducibility_LTw
import Definitions.hex_30.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTameRec
import Definitions.hex_97.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvGen
import Definitions.hex_91.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChevalleyUnitsStatement
import Definitions.hex_b3.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMain
import Definitions.hex_de.hex_80.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeIter
import Definitions.hex_50.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEps
import Definitions.hex_8d.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_NarrowBigHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType

theorem DiscreteGroups.sglob.DzType.narrowBig_holds (art : GlobalTheory.Published.GlobalArtinReciprocity) (chev : GlobalTheory.Published.ChevalleyUnits)
    (hX : GlobalTheory.Published.LocalLanglandsExists) (bern : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) : NarrowBig := by sorry
