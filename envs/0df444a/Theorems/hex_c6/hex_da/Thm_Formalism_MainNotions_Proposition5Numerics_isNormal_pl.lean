-- Prove2me | Theorems.hex_c6.hex_da.Thm_Formalism_MainNotions_Proposition5Numerics_isNormal_pl
-- name    : Formalism.MainNotions.Proposition5Numerics.isNormal_pl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:08:01.830214+00:00
-- url     : https://prove2.me/theorems/c6dae3c1-727e-53a8-88b4-e21d4f57865b
-- title:
--   Proposition5 Numerics: is Normal pl
-- statement:
--   The Proposition5 Numerics construction uses the is Normal pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean#L12-L15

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

theorem Formalism.MainNotions.Proposition5Numerics.isNormal_pl {n' r K : ℕ} (s : Fin n') (a : Fin r) :
    IsNormal r ((s, Fin.castAdd K a) : TV n' (r + K)) ↔ ¬ Even s.val := by sorry
