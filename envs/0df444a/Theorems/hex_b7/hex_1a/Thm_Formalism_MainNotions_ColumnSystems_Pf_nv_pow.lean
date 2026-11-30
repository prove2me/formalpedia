-- Prove2me | Theorems.hex_b7.hex_1a.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_pow
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nv_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:39:28.723853+00:00
-- url     : https://prove2.me/theorems/b71ad834-6bfe-5b9c-91a3-0d47a01dec2a
-- title:
--   Pf: nv pow
-- statement:
--   The Pf construction uses the nv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ChainEmbInj.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ChainEmbInj.lean#L27-L29

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
import Theorems.hex_04.hex_45.Thm_Formalism_MainNotions_G_Joints_nv_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {K σ : Type} [Field K]

theorem Formalism.MainNotions.ColumnSystems.Pf.nv_pow {v : σ} {F : MvPolynomial σ K} (h1 : v ∉ F.vars) (n : ℕ) : v ∉ (F ^ n).vars := by sorry
