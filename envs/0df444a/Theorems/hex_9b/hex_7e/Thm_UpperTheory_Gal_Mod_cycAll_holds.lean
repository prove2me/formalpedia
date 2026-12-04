-- Prove2me | Theorems.hex_9b.hex_7e.Thm_UpperTheory_Gal_Mod_cycAll_holds
-- name    : UpperTheory.Gal.Mod.cycAll_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:56:26.452136+00:00
-- url     : https://prove2.me/theorems/9b7e0218-e1e6-523e-b76a-aa2c349e0d7e
-- title:
--   Mod: cyc All holds
-- statement:
--   The Mod construction uses the cyc All holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/CycAllHolds.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/CycAllHolds.lean#L19-L20

import Definitions.hex_f8.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PResClosed
import Definitions.hex_a8.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PHensSplit
import Definitions.hex_3e.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PValLiftB
import Definitions.hex_4e.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PFibExt
import Definitions.hex_7a.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSecGen
import Definitions.hex_b5.hex_91.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PClopenAt
import Definitions.hex_71.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PWtVal
import Definitions.hex_a6.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PCycRes
import Definitions.hex_fa.hex_c1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PCycExt
import Definitions.hex_37.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PCycAll
import Definitions.hex_bf.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PNwtOne
import Definitions.hex_47.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PullHQComp
import Definitions.hex_d6.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_CycAllHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Mod

theorem UpperTheory.Gal.Mod.cycAll_holds : CycAll := by sorry
