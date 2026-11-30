-- Prove2me | Theorems.hex_8d.hex_91.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restYbc_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restYbc_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:27.290995+00:00
-- url     : https://prove2.me/theorems/8d91567e-8017-5f2e-a79b-b7666ae200e1
-- title:
--   Symmetric Form Blocks: rest Ybc of
-- statement:
--   The Symmetric Form Blocks construction uses the rest Ybc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDecompProved.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDecompProved.lean#L63-L76

import Definitions.hex_f0.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankEqSpanGen
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restYbc_of (hF : RestFunY) (hD : RestDecomp) (hC : RestClear) : RestYbc := by sorry
