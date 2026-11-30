-- Prove2me | Theorems.hex_7a.hex_98.Thm_P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_f06a77abc5c9
-- name    : P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_f06a77abc5c9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:19.614526+00:00
-- url     : https://prove2.me/theorems/7a984569-95d4-5704-94fc-1ba702a4d005
-- title:
--   P2 M Formalism Main Notions Lifting Theory hstr   mem f06a77abc5c9: P2 M Formalism Main Notions Lifting Theory hstr   mem f06a77abc5c9
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory hstr   mem f06a77abc5c9 construction uses the P2 M Formalism Main Notions Lifting Theory hstr   mem f06a77abc5c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3413-L3416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3413-L3416

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (O : Type) [CommRing O] (n p : ℕ)
variable {O n p}

theorem P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_f06a77abc5c9 : (letπ : LetA O n) ∈ hstrI O n p := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«hstr_π_mem» := P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_f06a77abc5c9
