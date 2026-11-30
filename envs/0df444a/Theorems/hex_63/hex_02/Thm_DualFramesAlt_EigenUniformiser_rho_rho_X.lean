-- Prove2me | Theorems.hex_63.hex_02.Thm_DualFramesAlt_EigenUniformiser_rho_rho_X
-- name    : DualFramesAlt.EigenUniformiser.rho_rho_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:19:35.730053+00:00
-- url     : https://prove2.me/theorems/63028ad7-17df-5e2e-a2ce-03e62fd16c26
-- title:
--   Eigen Uniformiser: rho rho X
-- statement:
--   The Eigen Uniformiser construction uses the rho rho X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L30-L31

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
variable (D : Data O Δ)

theorem DualFramesAlt.EigenUniformiser.rho_rho_X (δ ε : Δ) : D.ρ δ (D.ρ ε X) = D.ρ (δ * ε) X := by sorry
