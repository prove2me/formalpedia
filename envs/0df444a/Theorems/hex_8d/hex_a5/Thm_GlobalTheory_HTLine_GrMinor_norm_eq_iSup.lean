-- Prove2me | Theorems.hex_8d.hex_a5.Thm_GlobalTheory_HTLine_GrMinor_norm_eq_iSup
-- name    : GlobalTheory.HTLine.GrMinor.norm_eq_iSup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:44:31.486698+00:00
-- url     : https://prove2.me/theorems/8da538fa-d01e-5fd0-a521-d87c1a379a44
-- title:
--   Gr Minor: norm eq i Sup
-- statement:
--   The Gr Minor construction uses the norm eq i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PresentationTangentCombination.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PresentationTangentCombination.lean#L54-L58

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PresentationTangentCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.GrMinor
open GlobalTheory.LineNorm

theorem GlobalTheory.HTLine.GrMinor.norm_eq_iSup {κ : Type} [Fintype κ] [Nonempty κ] {S : Type} [NormedField S] (f : κ → S) :
    ‖f‖ = ⨆ i, ‖f i‖ := by sorry
