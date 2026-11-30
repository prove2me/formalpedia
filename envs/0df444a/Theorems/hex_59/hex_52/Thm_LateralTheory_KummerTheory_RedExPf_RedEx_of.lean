-- Prove2me | Theorems.hex_59.hex_52.Thm_LateralTheory_KummerTheory_RedExPf_RedEx_of
-- name    : LateralTheory.KummerTheory.RedExPf.RedEx_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:34:43.122947+00:00
-- url     : https://prove2.me/theorems/595225e1-cbd8-5958-8847-c0b1ea6c6332
-- title:
--   Red Ex Pf: Red Ex of
-- statement:
--   The Red Ex Pf construction uses the Red Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedExPf.lean#L15-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedExPf.lean#L15-L64

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_1c.hex_30.Def_Development_EtaleCohomology_KummerTheory_RedExPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedExPf
open LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.RedExPf.RedEx_of (hZ : ZHom) (hT : LateralTheory.EtaleFoundations.EtaleTateTwistSectionsLocallyGenerated) (hP : LateralTheory.EtaleFoundations.PrimitiveRootsOfUnityBasicIdentities) : RedEx := by sorry
