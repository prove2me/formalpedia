-- Prove2me | Theorems.hex_49.hex_0b.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_partA_of_partAT
-- name    : Formalism.MainNotions.BlochKatoReduction.Gen.partA_of_partAT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:57:58.445854+00:00
-- url     : https://prove2.me/theorems/490b0095-2ccd-4471-af70-3a3d3b1f8600
-- title:
--   Gen: part A of part AT
-- statement:
--   The Gen construction uses the part A of part AT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CurveIdealTorusProperties.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CurveIdealTorusProperties.lean#L16-L29

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoReduction
open Formalism.MainNotions.BlochKatoReduction.Gen
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (bkP : BKPh X)

theorem Formalism.MainNotions.BlochKatoReduction.Gen.partA_of_partAT (i : X.Tw) (Q : Finset (HeightOneSpectrum (𝓞 D.host.E))) (k' : ℕ)
    (ψ' : X.RCG i Q →* (X.Ok i k')ˣ) (eps' : ℝ) (h : partAT bkP i Q k' ψ' eps') :
    partA bkP i Q k' ψ' eps' := by sorry
