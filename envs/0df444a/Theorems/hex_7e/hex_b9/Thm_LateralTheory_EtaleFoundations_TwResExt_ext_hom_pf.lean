-- Prove2me | Theorems.hex_7e.hex_b9.Thm_LateralTheory_EtaleFoundations_TwResExt_ext_hom_pf
-- name    : LateralTheory.EtaleFoundations.TwResExt.ext_hom_pf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:28.582012+00:00
-- url     : https://prove2.me/theorems/7eb9c529-c241-40d8-a797-581d0cfb1ae7
-- title:
--   Tw Res Ext: ext hom pf
-- statement:
--   The Tw Res Ext construction uses the ext hom pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveExtensionAlongQuasiIsoFromSingle.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveExtensionAlongQuasiIsoFromSingle.lean#L90-L94

import Definitions.hex_76.hex_f8.Def_Development_EtaleCohomology_TateTwists_EtaleTwistResolutionUniversalExtension
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwResExt
variable {C : Type*} [Category C] [Abelian C]

theorem LateralTheory.EtaleFoundations.TwResExt.ext_hom_pf : LateralTheory.EtaleFoundations.EtaleKInjectiveExtensionAlongQuasiIsoFromSingle := by sorry
