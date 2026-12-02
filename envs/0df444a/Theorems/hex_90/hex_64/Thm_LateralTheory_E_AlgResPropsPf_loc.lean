-- Prove2me | Theorems.hex_90.hex_64.Thm_LateralTheory_E_AlgResPropsPf_loc
-- name    : LateralTheory.E.AlgResPropsPf.loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:39:50.563059+00:00
-- url     : https://prove2.me/theorems/9064f6e1-b0a3-5278-a375-000edaf4eac5
-- title:
--   Alg Res Props Pf: loc
-- statement:
--   The Alg Res Props Pf construction uses the loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgResPropsPf.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgResPropsPf.lean#L24-L36

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.AlgResPropsPf
open LateralTheory.E.t_E3Cut

theorem LateralTheory.E.AlgResPropsPf.loc (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (S : Submonoid A) [IsLocalization S B] :
    AlgRes (CommRingCat.ofHom (algebraMap A B)) := by sorry
