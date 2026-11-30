-- Prove2me | Theorems.hex_4e.hex_fa.Thm_UpperTheory_Ru_crystallineComparison_Th_face_snoc_castSucc
-- name    : UpperTheory.Ru.crystallineComparison.Th.face_snoc_castSucc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:24.313906+00:00
-- url     : https://prove2.me/theorems/4efa3fd0-8694-56de-8da8-014a737a7728
-- title:
--   Th: face snoc cast Succ
-- statement:
--   The Th construction uses the face snoc cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/FaceSnocCastSucc.lean#L179-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/FaceSnocCastSucc.lean#L179-L181

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_83.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceSnocCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory
open GlobalTheory.CatH (face toLast)
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
variable {E : Type*} [Category E] {m : ℕ} (s : ComposableArrows E (m + 1)) {X : E} (a : s.obj (Fin.last (m + 1)) ⟶ X)

theorem UpperTheory.Ru.crystallineComparison.Th.face_snoc_castSucc (i : Fin (m + 2)) : face i.castSucc (snoc s a) = snoc (face i s) (toLast i s ≫ a) := by sorry
