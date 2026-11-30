-- Prove2me | Theorems.hex_9d.hex_21.Thm_PositivityTheory_Rg_Cz_CGlue_cx_mul
-- name    : PositivityTheory.Rg.Cz.CGlue.cx_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:26.58582+00:00
-- url     : https://prove2.me/theorems/9d218cf5-3ebb-578b-80af-65745c378aed
-- title:
--   CGlue: cx mul
-- statement:
--   The CGlue construction uses the cx mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CoefficientGluing/CoefGlueHolds.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CoefficientGluing/CoefGlueHolds.lean#L38-L41

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Definitions.hex_6b.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CoefficientGluing_SumFinVal
import Definitions.hex_2f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalCharacterQuantumDet
import Definitions.hex_c5.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CoefficientGluing_CoefGlueHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct Classical
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.CGlue

theorem PositivityTheory.Rg.Cz.CGlue.cx_mul {E : Type} [Field E] {a : ℕ} {A B : Type} [Fintype A] [Fintype B] (τ : E →+* ℂ)
    (φ : Lie E a → Matrix A A ℂ) (ψ : Lie E a → Matrix B B ℂ) (J : Matrix A B ℂ) (h : ∀ X, φ X * J = J * ψ X)
    (i j : Fin a) : cx τ φ i j * J = J * cx τ ψ i j := by sorry
