-- Prove2me | Theorems.hex_9b.hex_74.Thm_Formalism_MainNotions_Proposition5Numerics_castVK_inj
-- name    : Formalism.MainNotions.Proposition5Numerics.castVK_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:08:50.113705+00:00
-- url     : https://prove2.me/theorems/9b742cb8-27bb-56aa-8a3e-504974cef97c
-- title:
--   Proposition5 Numerics: cast VK inj
-- statement:
--   The Proposition5 Numerics construction uses the cast VK inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean#L94-L97

import Definitions.hex_c2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_HomCompRename
import Definitions.hex_fc.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDegF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData

theorem Formalism.MainNotions.Proposition5Numerics.castVK_inj {n' k r K : ℕ} (hk : k = r + K) : Function.Injective (castVK (n' := n') hk) := by sorry
