-- Prove2me | Theorems.hex_b5.hex_90.Thm_P2M_GlobalTheory_InertLagChar_at_mul_right__b7a3195f793e
-- name    : P2M_GlobalTheory_InertLagChar_at_mul_right__b7a3195f793e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:20:17.599182+00:00
-- url     : https://prove2.me/theorems/b590fe59-4aa9-5b93-8583-3e2104d09b13
-- title:
--   P2 M Global Theory Inert Lag Char at mul right  b7a3195f793e: P2 M Global Theory Inert Lag Char at mul right  b7a3195f793e
-- statement:
--   The P2 M Global Theory Inert Lag Char at mul right  b7a3195f793e construction uses the P2 M Global Theory Inert Lag Char at mul right  b7a3195f793e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilOperatorDiagonalIntegralHeisenbergPoi.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilOperatorDiagonalIntegralHeisenbergPoi.lean#L18-L20

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_de.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormEqZeroOfLagrangianAtPlace
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilOperatorDiagonalIntegralHeisenbergPoi
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertVacLag GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertLagChar

theorem P2M_GlobalTheory_InertLagChar_at_mul_right__b7a3195f793e {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : Pl F}
    {a b c : Type} [Fintype b] {z : Matrix a b (AE F E)} (hz : At (evFin F v) z) (P : Matrix b c (AE F E)) :
    At (evFin F v) (z * P) := by sorry

alias «GlobalTheory».«InertLagChar».«at_mul_right'» := P2M_GlobalTheory_InertLagChar_at_mul_right__b7a3195f793e
