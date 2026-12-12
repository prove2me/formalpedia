-- Prove2me | Theorems.hex_63.hex_95.Thm_Formalism_MainNotions_Proposition5Numerics_isNormal_no
-- name    : Formalism.MainNotions.Proposition5Numerics.isNormal_no
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:13:08.677941+00:00
-- url     : https://prove2.me/theorems/639569fb-d61d-526f-a9e0-7543da731262
-- title:
--   Proposition5 Numerics: is Normal no
-- statement:
--   The Proposition5 Numerics construction uses the is Normal no property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean#L17-L20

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

theorem Formalism.MainNotions.Proposition5Numerics.isNormal_no {n' r K : ℕ} (s : Fin n') (b : Fin K) :
    IsNormal r ((s, Fin.natAdd r b) : TV n' (r + K)) ↔ Even s.val := by sorry
