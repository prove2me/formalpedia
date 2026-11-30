-- Prove2me | Theorems.hex_72.hex_0c.Thm_Formalism_MainNotions_N_K_Norm_splitMat_map
-- name    : Formalism.MainNotions.N.K.Norm.splitMat_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:56:46.851098+00:00
-- url     : https://prove2.me/theorems/720c0a7c-bfb2-52c9-9050-5e296c5f7f4f
-- title:
--   Norm: split Mat map
-- statement:
--   The Norm construction uses the split Mat map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L27-L30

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

theorem Formalism.MainNotions.N.K.Norm.splitMat_map {O' : Type} [CommRing O'] (f : O →+* O') (A : Matrix (Fin r) (Fin r) O) (d : Fin t → O) :
    (splitMat A d).map f = splitMat (A.map f) (fun c => f (d c)) := by sorry
