-- Prove2me | Theorems.hex_d7.hex_21.Thm_GlobalTheory_T_exists_block_unipotent_triangularizing
-- name    : GlobalTheory.T.exists_block_unipotent_triangularizing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:53:48.984363+00:00
-- url     : https://prove2.me/theorems/d72178e6-4152-525d-8470-817b963c6435
-- title:
--   T: exists block unipotent triangularizing
-- statement:
--   The T construction uses the exists block unipotent triangularizing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockUnipotentTriangularizingStatement.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockUnipotentTriangularizingStatement.lean#L14-L17

import Mathlib
import Definitions.hex_b2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUnipotentTriangularizing
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_61.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUnipotentTriangularizingStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_block_unipotent_triangularizing : ∀ {R : Type} [CommRing R] {κ : Type} [Fintype κ] (bl : κ → ℕ) {g : ℕ} (P : Matrix (Fin g) κ R) (w : κ ≃ Fin g),
    (∀ k : ℕ, IsUnit (minor bl w k P)) →
    ∃ Q : Matrix κ κ R, BlockUni bl Q ∧ Q.det = 1 ∧ ∀ z z', bl z < bl z' → (P * Q) (w z) z' = 0 := by sorry
