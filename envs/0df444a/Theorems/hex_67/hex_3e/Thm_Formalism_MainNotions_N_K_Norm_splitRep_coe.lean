-- Prove2me | Theorems.hex_67.hex_3e.Thm_Formalism_MainNotions_N_K_Norm_splitRep_coe
-- name    : Formalism.MainNotions.N.K.Norm.splitRep_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:05:20.124221+00:00
-- url     : https://prove2.me/theorems/673e8241-7259-53e9-9a93-6fe1ada15079
-- title:
--   Norm: split Rep coe
-- statement:
--   The Norm construction uses the split Rep coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L80-L82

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
variable {Γ : Type} [Group Γ]

theorem Formalism.MainNotions.N.K.Norm.splitRep_coe (ρ : Γ →* GL (Fin r) O) (χ : ℕ → Γ →* Oˣ) (g : Γ) :
    ((splitRep (t := t) ρ χ g : GL _ _) : Matrix (Fin (r + t)) (Fin (r + t)) O) =
      splitMat ((ρ g : GL _ _) : Matrix _ _ O) (chiVec t χ g) := by sorry
