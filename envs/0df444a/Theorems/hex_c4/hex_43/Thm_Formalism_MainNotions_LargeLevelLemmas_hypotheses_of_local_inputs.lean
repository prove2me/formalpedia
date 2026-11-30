-- Prove2me | Theorems.hex_c4.hex_43.Thm_Formalism_MainNotions_LargeLevelLemmas_hypotheses_of_local_inputs
-- name    : Formalism.MainNotions.LargeLevelLemmas.hypotheses_of_local_inputs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:56:18.346456+00:00
-- url     : https://prove2.me/theorems/c4435d6f-921e-49e7-a1fb-c69349389798
-- title:
--   Large Level Lemmas: hypotheses of local inputs
-- statement:
--   The Large Level Lemmas construction uses the hypotheses of local inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LargeLevelLemmas.lean#L161-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LargeLevelLemmas.lean#L161-L168

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {D : D7}

theorem Formalism.MainNotions.LargeLevelLemmas.hypotheses_of_local_inputs {i : D.nd.Loc} {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
    {ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} {π : D.nd.X i}
    {dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i} {lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ}
    {e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ} {cB : ℕ} (h : admitted i r ρ π)
    (hR : Formalism.MainNotions.TruncatedSeriesCountingIdentities.LengthBoundAtPlaces i r ρ π dc lenRow) (hL : Formalism.MainNotions.TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc e')
    (hT : Formalism.MainNotions.TruncatedSeriesCountingIdentities.admTB i r π cB) : Formalism.MainNotions.TruncatedSeriesCountingIdentities.admitted i r ρ π dc lenRow e' cB := by sorry
