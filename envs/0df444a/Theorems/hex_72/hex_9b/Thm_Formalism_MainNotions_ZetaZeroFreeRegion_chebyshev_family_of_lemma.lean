-- Prove2me | Theorems.hex_72.hex_9b.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_chebyshev_family_of_lemma
-- name    : Formalism.MainNotions.ZetaZeroFreeRegion.chebyshev_family_of_lemma
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:10:20.645013+00:00
-- url     : https://prove2.me/theorems/729bc2a8-5079-55d5-8880-1adc4c42618f
-- title:
--   Zeta Zero Free Region: chebyshev family of lemma
-- statement:
--   The Zeta Zero Free Region construction uses the chebyshev family of lemma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L38-L44

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.ZetaZeroFreeRegion.chebyshev_family_of_lemma (Fm : DFamP) (ε0 : ℝ)
    (h : ∀ ε h0 h1, ShortIntervalPrimes.Conclusion1Family (Fm ε h0 h1)) : ZetaZeroFreeRegion.FamilyLemmaTwoOne Fm ε0 := by sorry
