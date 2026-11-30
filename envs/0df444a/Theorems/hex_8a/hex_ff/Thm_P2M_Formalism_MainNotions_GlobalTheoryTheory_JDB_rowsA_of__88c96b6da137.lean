-- Prove2me | Theorems.hex_8a.hex_ff.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_rowsA_of__88c96b6da137
-- name    : P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_rowsA_of__88c96b6da137
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:47:16.925059+00:00
-- url     : https://prove2.me/theorems/8affcf5d-cc42-5469-b28f-ded4b585e7af
-- title:
--   P2 M Formalism Main Notions Global Theory Theory JDB rows A of  88c96b6da137: P2 M Formalism Main Notions Global Theory Theory JDB rows A of  88c96b6da137
-- statement:
--   The P2 M Formalism Main Notions Global Theory Theory JDB rows A of  88c96b6da137 construction uses the P2 M Formalism Main Notions Global Theory Theory JDB rows A of  88c96b6da137 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L205-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L205-L263

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits

theorem P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_rowsA_of__88c96b6da137 {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (S : SizesAt L) (hx : (44 : ℝ) ^ 4 ≤ L.sc.x) (CY : ℝ)
    (hg : ∀ i : Fin 2, Real.log (D.host.g i : ℝ) ≤ CY * L.sc.L) :
    StandardLattice.RowsA D L.sc CY ((D.s.Del : ℚ) : ℝ) := by sorry

alias «Formalism».«MainNotions».«GlobalTheoryTheory».«JDB».«rowsA_of'» := P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_rowsA_of__88c96b6da137
