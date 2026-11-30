-- Prove2me | Theorems.hex_b4.hex_61.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_apply_eq
-- name    : Formalism.MainNotions.N.K.Norm.IsConjM.apply_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:27:52.712256+00:00
-- url     : https://prove2.me/theorems/b4618f6b-fc18-57d3-8909-c630c710206f
-- title:
--   Is Conj M: apply eq
-- statement:
--   The Is Conj M construction uses the apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L197-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L197-L200

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {Γ : Type} {K : Type} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.N.K.Norm.IsConjM.apply_eq {M M' : Γ → Matrix n n K} (h : IsConjM M M') (g : Γ) :
    ∃ P Q : Matrix n n K, P * Q = 1 ∧ Q * P = 1 ∧ M' g = P * M g * Q := by sorry
