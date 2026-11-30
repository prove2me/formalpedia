-- Prove2me | Theorems.hex_78.hex_d4.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_repX_apply
-- name    : Formalism.MainNotions.N.RepresentationBoundsCohomology.repX_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:32:27.77955+00:00
-- url     : https://prove2.me/theorems/78d4d24d-07d6-5e19-a362-b2961ed63b05
-- title:
--   Representation Bounds Cohomology: rep X apply
-- statement:
--   The Representation Bounds Cohomology construction uses the rep X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GoodCongruenceDataOf.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GoodCongruenceDataOf.lean#L22-L22

import Definitions.hex_a6.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEqOfProdEq
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_3b.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_GoodCongruenceDataOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
  Formalism.MainNotions.N.Inst Formalism.MainNotions.LargeLevelLemmas.Br
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)

theorem Formalism.MainNotions.N.RepresentationBoundsCohomology.repX_apply (γ : GE N) (x : N.X i) : repX N r γ x = rO N i r x γ := by sorry
