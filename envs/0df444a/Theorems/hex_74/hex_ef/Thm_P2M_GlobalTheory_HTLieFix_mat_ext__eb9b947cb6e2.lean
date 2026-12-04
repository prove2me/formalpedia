-- Prove2me | Theorems.hex_74.hex_ef.Thm_P2M_GlobalTheory_HTLieFix_mat_ext__eb9b947cb6e2
-- name    : P2M_GlobalTheory_HTLieFix_mat_ext__eb9b947cb6e2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:07.698171+00:00
-- url     : https://prove2.me/theorems/74ef6a72-5c7f-5074-b5e2-1ccee9eebc1f
-- title:
--   P2 M Global Theory HTLie Fix mat ext  eb9b947cb6e2: P2 M Global Theory HTLie Fix mat ext  eb9b947cb6e2
-- statement:
--   The P2 M Global Theory HTLie Fix mat ext  eb9b947cb6e2 construction uses the P2 M Global Theory HTLie Fix mat ext  eb9b947cb6e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentFixLine.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentFixLine.lean#L27-L29

import Mathlib
import Definitions.hex_13.hex_12.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainFibFinite
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentCoordsBaseChangeSmoothCommGroupStatement
import Definitions.hex_1a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultIffFinrankCommonEigenspaceCoords
import Definitions.hex_cd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFixLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IwLevel
open GlobalTheory GlobalTheory.HTLieFix

theorem P2M_GlobalTheory_HTLieFix_mat_ext__eb9b947cb6e2 {n : ℕ} {C : Type} [CommRing C] {A B : Matrix (Fin n) (Fin n) C}
    (h : ∀ v, A.mulVec v = B.mulVec v) : A = B := by sorry

alias «GlobalTheory».«HTLieFix».«mat_ext'» := P2M_GlobalTheory_HTLieFix_mat_ext__eb9b947cb6e2
