-- Prove2me | Theorems.hex_92.hex_3b.Thm_P2M_LateralTheory_EtaleFoundations_ResSecPf_d01__0e270bfc70d6
-- name    : P2M_LateralTheory_EtaleFoundations_ResSecPf_d01__0e270bfc70d6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:13.858469+00:00
-- url     : https://prove2.me/theorems/923b14a7-0f67-5de6-a2ce-ebe2f62ba0c7
-- title:
--   P2 M Lateral Theory Etale Foundations Res Sec Pf d01  0e270bfc70d6: P2 M Lateral Theory Etale Foundations Res Sec Pf d01  0e270bfc70d6
-- statement:
--   The P2 M Lateral Theory Etale Foundations Res Sec Pf d01  0e270bfc70d6 construction uses the P2 M Lateral Theory Etale Foundations Res Sec Pf d01  0e270bfc70d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionInitialShortComplex.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionInitialShortComplex.lean#L43-L47

import Definitions.hex_d5.hex_0e.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionSectionsLocallyExact
import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ResSecPf
variable (R : Type) [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_ResSecPf_d01__0e270bfc70d6 (F : Shv R) : ((injectiveResolution F).cochainComplexXIso 0 0 rfl).hom ≫
    (injectiveResolution F).cocomplex.d 0 1 = (injectiveResolution F).cochainComplex.d 0 1 ≫
      ((injectiveResolution F).cochainComplexXIso 1 1 rfl).hom := by sorry

alias «LateralTheory».«EtaleFoundations».«ResSecPf».«d01'» := P2M_LateralTheory_EtaleFoundations_ResSecPf_d01__0e270bfc70d6
