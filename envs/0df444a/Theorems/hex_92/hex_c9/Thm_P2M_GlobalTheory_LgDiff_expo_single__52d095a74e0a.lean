-- Prove2me | Theorems.hex_92.hex_c9.Thm_P2M_GlobalTheory_LgDiff_expo_single__52d095a74e0a
-- name    : P2M_GlobalTheory_LgDiff_expo_single__52d095a74e0a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:19:52.690589+00:00
-- url     : https://prove2.me/theorems/92c9aa21-9be1-5f13-ae8a-334e9694476c
-- title:
--   P2 M Global Theory Lg Diff expo single  52d095a74e0a: P2 M Global Theory Lg Diff expo single  52d095a74e0a
-- statement:
--   The P2 M Global Theory Lg Diff expo single  52d095a74e0a construction uses the P2 M Global Theory Lg Diff expo single  52d095a74e0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGreenDifferenceDeterminantLe.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGreenDifferenceDeterminantLe.lean#L24-L26

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_7b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsLogGrNormSubLe
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.HTFrame
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal Limits
open GlobalTheory GlobalTheory.LgDiff
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
open Classical

theorem P2M_GlobalTheory_LgDiff_expo_single__52d095a74e0a (a : Sym E) (n : ℤ) (x : Letter Dw) :
    expo Dw (Finsupp.single a n) x = if letterOf Dw a.2.2 = some x then n else 0 := by sorry

alias «GlobalTheory».«LgDiff».«expo_single'» := P2M_GlobalTheory_LgDiff_expo_single__52d095a74e0a
