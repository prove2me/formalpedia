-- Prove2me | Theorems.hex_9c.hex_c5.Thm_GlobalTheory_T_scaledShortLattice_le_of_shortGenerator_bound
-- name    : GlobalTheory.T.scaledShortLattice_le_of_shortGenerator_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:45:09.732658+00:00
-- url     : https://prove2.me/theorems/9cc5432a-22d2-5355-a5db-53cf972834c7
-- title:
--   T: scaled Short Lattice le of short Generator bound
-- statement:
--   The T construction uses the scaled Short Lattice le of short Generator bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledShortLatticeLeOfShortGeneratorBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledShortLatticeLeOfShortGeneratorBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_46.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledShortLatticeLeOfShortGeneratorBound
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_9c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledShortLatticeLeOfShortGeneratorBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.scaledShortLattice_le_of_shortGenerator_bound : ShortBoundSt → ∀ (D : D7) (T : Top D) (h : LawsP T) (_hs : LawsSh T) (j : ℕ) (hj : InR D j) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D), Oriented T EX → ∀ (w : WeightFamilies.Wt D j) (a b : ℕ) (s : 𝓞 T.Q.c.F), c2 D w ≤ a → Formalism.MainNotions.DIV.Cons.cHalf w ≤ b → s = (zOwnP D (T.dδ j w.n).pd w : 𝓞 T.Q.c.F) * nnW (recB h.toLawsCore) hinj EX w * (pPow D a b b : 𝓞 T.Q.c.F) → (recPJ h j hj).Thc s w ≤ (recB h.toLawsCore).Mlat j w := by sorry
