-- Prove2me | Theorems.hex_d0.hex_1c.Thm_LateralTheory_EtaleFoundations_TwResExt_qh_iso
-- name    : LateralTheory.EtaleFoundations.TwResExt.qh_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:02.512862+00:00
-- url     : https://prove2.me/theorems/d01cfc63-6c15-51d7-93f0-d799e8bbf442
-- title:
--   Tw Res Ext: qh iso
-- statement:
--   The Tw Res Ext construction uses the qh iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveExtensionAlongQuasiIsoFromSingle.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveExtensionAlongQuasiIsoFromSingle.lean#L42-L45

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
attribute [local instance] HasDerivedCategory.standard

theorem LateralTheory.EtaleFoundations.TwResExt.qh_iso {S T : CochainComplex C ℤ} (ε : S ⟶ T) [QuasiIso ε] :
    IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map ε)) := by sorry
