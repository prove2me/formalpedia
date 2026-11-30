-- Prove2me | Theorems.hex_d2.hex_d8.Thm_Formalism_MainNotions_N_K_Norm_splitMat_natAdd
-- name    : Formalism.MainNotions.N.K.Norm.splitMat_natAdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:40:09.73592+00:00
-- url     : https://prove2.me/theorems/d2d8bc4c-eb9c-5713-b779-09dec3055150
-- title:
--   Norm: split Mat nat Add
-- statement:
--   The Norm construction uses the split Mat nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L36-L38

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
variable {O : Type} [CommRing O] {r t : ℕ}

theorem Formalism.MainNotions.N.K.Norm.splitMat_natAdd (A : Matrix (Fin r) (Fin r) O) (d : Fin t → O) (c : Fin t) :
    splitMat A d (Fin.natAdd r c) (Fin.natAdd r c) = d c := by sorry
