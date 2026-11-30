-- Prove2me | Theorems.hex_8a.hex_9a.Thm_Formalism_MainNotions_EmbeddingTypes_locC_self
-- name    : Formalism.MainNotions.EmbeddingTypes.locC_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:00:12.427844+00:00
-- url     : https://prove2.me/theorems/8a9adaab-09a4-5187-97cc-6abe842a38ac
-- title:
--   Embedding Types: loc C self
-- statement:
--   The Embedding Types construction uses the loc C self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L886-L892
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L886-L892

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
variable {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)}
  {hw : w ∈ placesOver D.host.E (D.nd.l i)}

theorem Formalism.MainNotions.EmbeddingTypes.locC_self {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) :
    locC (CoefExt.self i w hw) M = Br.loc D.nbr i w hw M := by sorry
