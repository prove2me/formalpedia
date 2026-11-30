-- Prove2me | Theorems.hex_9a.hex_bf.Thm_Formalism_MainNotions_N_K_Norm_splitMat_off
-- name    : Formalism.MainNotions.N.K.Norm.splitMat_off
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:40:10.709217+00:00
-- url     : https://prove2.me/theorems/9abfc349-5e87-5db1-a0b8-da19578dd1d5
-- title:
--   Norm: split Mat off
-- statement:
--   The Norm construction uses the split Mat off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L40-L50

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

theorem Formalism.MainNotions.N.K.Norm.splitMat_off (A : Matrix (Fin r) (Fin r) O) (d : Fin t → O) (a b : Fin (r + t))
    (h : RepresentationBoundsCohomology.blkG r t a ≠ RepresentationBoundsCohomology.blkG r t b) : splitMat A d a b = 0 := by sorry
