-- Prove2me | Theorems.hex_b6.hex_f6.Thm_P2M_LateralTheory_E_OverMVPf_kk_snd__5beb9e84beba
-- name    : P2M_LateralTheory_E_OverMVPf_kk_snd__5beb9e84beba
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:32:09.371584+00:00
-- url     : https://prove2.me/theorems/b6f6111c-eb7c-5930-8b58-08f0c05164cb
-- title:
--   P2 M Lateral Theory E Over MVPf kk snd  5beb9e84beba: P2 M Lateral Theory E Over MVPf kk snd  5beb9e84beba
-- statement:
--   The P2 M Lateral Theory E Over MVPf kk snd  5beb9e84beba construction uses the P2 M Lateral Theory E Over MVPf kk snd  5beb9e84beba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L78-L79

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
open LateralTheory LateralTheory.E LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}

theorem P2M_LateralTheory_E_OverMVPf_kk_snd__5beb9e84beba (p : X ⟶ S) (V W : S.Opens) : kk p V W ≫ pullback.snd p (V ⊓ W).ι ≫ (V ⊓ W).ι = g0 p V W := by sorry

alias «LateralTheory».«E».«OverMVPf».«kk_snd'» := P2M_LateralTheory_E_OverMVPf_kk_snd__5beb9e84beba
