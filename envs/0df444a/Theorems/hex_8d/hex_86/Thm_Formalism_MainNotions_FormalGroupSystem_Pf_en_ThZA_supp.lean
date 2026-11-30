-- Prove2me | Theorems.hex_8d.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_ThZA_supp
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.en_ThZA_supp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:32:24.163412+00:00
-- url     : https://prove2.me/theorems/8d8656cd-f0ec-56d1-927d-f3ce97a66f4d
-- title:
--   Pf: en Th ZA supp
-- statement:
--   The Pf construction uses the en Th ZA supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EnInParamKProd.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EnInParamKProd.lean#L140-L143

import Definitions.hex_7f.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FacEmbDomain
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.en_ThZA_supp (K' : Type) [Field K'] [Algebra (K0 p) K'] (j : ℕ) (v : X.Pl)
    {f : MvPowerSeries (X.EA j ⊕ X.EA j) K'} (hf : f ∈ Gen.SuppOn (en_pi X j) v) :
    X.ThZA K' j f ∈ Gen.SuppOn (Sigma.fst : X.ZA j → X.Pl) v := by sorry
