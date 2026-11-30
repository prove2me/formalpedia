-- Prove2me | Theorems.hex_5f.hex_89.Thm_Formalism_MainNotions_N_K_Norm_splitMat_castAdd
-- name    : Formalism.MainNotions.N.K.Norm.splitMat_castAdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:46:58.875262+00:00
-- url     : https://prove2.me/theorems/5f8941a7-2c8e-41c4-9ac3-23b9293aa10a
-- title:
--   Norm: split Mat cast Add
-- statement:
--   The Norm construction uses the split Mat cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L32-L34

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

theorem Formalism.MainNotions.N.K.Norm.splitMat_castAdd (A : Matrix (Fin r) (Fin r) O) (d : Fin t → O) (a b : Fin r) :
    splitMat A d (Fin.castAdd t a) (Fin.castAdd t b) = A a b := by sorry
