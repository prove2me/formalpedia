-- Prove2me | Theorems.hex_7d.hex_e1.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_eG_apply
-- name    : Formalism.MainNotions.N.RepresentationBoundsCohomology.eG_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:57:25.621388+00:00
-- url     : https://prove2.me/theorems/7de1282a-71c9-416b-a94a-f570f3561b01
-- title:
--   Representation Bounds Cohomology: e G apply
-- statement:
--   The Representation Bounds Cohomology construction uses the e G apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEqOfProdEq.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEqOfProdEq.lean#L30-L31

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_a6.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEqOfProdEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
open Matrix Polynomial Formalism.RepresentationBoundsCohomology.ringDataObjects
variable (r t : ℕ)
variable (K : Type) [CommRing K]

theorem Formalism.MainNotions.N.RepresentationBoundsCohomology.eG_apply (u : Fin (r + t) → K) :
    eG r t K u = (fun a => u (Fin.castAdd t a), fun c => u (Fin.natAdd r c)) := by sorry
