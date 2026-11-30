-- Prove2me | Theorems.hex_63.hex_8f.Thm_PositivityTheory_Rg_Cz_CGlue_prod_coord_det
-- name    : PositivityTheory.Rg.Cz.CGlue.prod_coord_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:38:27.762133+00:00
-- url     : https://prove2.me/theorems/638f6a43-5b0e-5d29-9646-a7dbed132420
-- title:
--   CGlue: prod coord det
-- statement:
--   The CGlue construction uses the prod coord det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CoefficientGluing/CoefGlueHolds.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CoefficientGluing/CoefGlueHolds.lean#L15-L28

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

theorem PositivityTheory.Rg.Cz.CGlue.prod_coord_det {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (k : Kinf E a) :
    ∏ τ : E →+* ℂ, coord τ (k.1.det) = 1 := by sorry
