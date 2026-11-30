-- Prove2me | Theorems.hex_a7.hex_e6.Thm_Formalism_MainNotions_EmbeddingTypes_jump_and_length_of_admitted
-- name    : Formalism.MainNotions.EmbeddingTypes.jump_and_length_of_admitted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:30:53.050329+00:00
-- url     : https://prove2.me/theorems/a7e6f530-c213-58b1-98e6-5b320ab910f7
-- title:
--   Embedding Types: jump and length of admitted
-- statement:
--   The Embedding Types construction uses the jump and length of admitted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L1005-L1011
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L1005-L1011

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
open Formalism.MainNotions.TruncatedSeriesCountingIdentities (Decl CoefExt locC)
variable {D : D7}
variable (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Decl D i)
variable {ep : Bool}

theorem Formalism.MainNotions.EmbeddingTypes.jump_and_length_of_admitted (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ)
    (hA : admitted i r ρ π dc ep e' c0 cB) (hL : hypL i) (hD : hypDecl i dc ep) (hπ : π ∈ D.nd.Z i) :
    JumpConditions i ρ π dc ∧ ColengthRowPlaceBound i r ρ π dc e' c0 := by sorry
