-- Prove2me | Theorems.hex_cf.hex_28.Thm_Formalism_MainNotions_N_K_Norm_conj_sub_smul
-- name    : Formalism.MainNotions.N.K.Norm.conj_sub_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:29:01.504703+00:00
-- url     : https://prove2.me/theorems/cf282914-c2bf-58e9-b888-2c285bbf1987
-- title:
--   Norm: conj sub smul
-- statement:
--   The Norm construction uses the conj sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L505-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L505-L507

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
variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K] {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.N.K.Norm.conj_sub_smul (P Q : Matrix n n K) (h1 : P * Q = 1) (X : Matrix n n K) (c : K) :
    P * X * Q - c • 1 = P * (X - c • 1) * Q := by sorry
