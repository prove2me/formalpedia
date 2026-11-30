-- Prove2me | Theorems.hex_c6.hex_a7.Thm_Formalism_MainNotions_N_K_Norm_map_twistM
-- name    : Formalism.MainNotions.N.K.Norm.map_twistM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:29:39.386149+00:00
-- url     : https://prove2.me/theorems/c6a75e45-dbf5-5c14-ab7a-c07044358a38
-- title:
--   Norm: map twist M
-- statement:
--   The Norm construction uses the map twist M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L218-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L218-L221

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
variable {Γ : Type} [Group Γ] {O K : Type} [CommRing O] [CommRing K] {k : ℕ} (f : O →+* K)

theorem Formalism.MainNotions.N.K.Norm.map_twistM (M : Γ →* Matrix (Fin k) (Fin k) O) (χ : Γ →* Oˣ) (g : Γ) :
    (twistM M χ g).map f = f ((χ g : Oˣ) : O) • (M g).map f := by sorry
