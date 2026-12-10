-- Prove2me | Theorems.hex_60.hex_af.Thm_P2M_GlobalTheory_Mem_Col2_TC_ChTw_Match_carries_inv__de2c5df1b9ff
-- name    : P2M_GlobalTheory_Mem_Col2_TC_ChTw_Match_carries_inv__de2c5df1b9ff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:56:29.280794+00:00
-- url     : https://prove2.me/theorems/60af4155-0d55-5950-8187-91c8640fb20f
-- title:
--   P2 M Global Theory Mem Col2 TC Ch Tw Match carries inv  de2c5df1b9ff: P2 M Global Theory Mem Col2 TC Ch Tw Match carries inv  de2c5df1b9ff
-- statement:
--   The P2 M Global Theory Mem Col2 TC Ch Tw Match carries inv  de2c5df1b9ff construction uses the P2 M Global Theory Mem Col2 TC Ch Tw Match carries inv  de2c5df1b9ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalConditionsConjUnitaryKeepsStdLattice.lean#L162-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalConditionsConjUnitaryKeepsStdLattice.lean#L162-L169

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_ec.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDeterminantEqNormOneClassOfLevel
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConditionsConjUnitaryKeepsStdLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_Mem_Col2_TC_ChTw_Match_carries_inv__de2c5df1b9ff [StarRing E] {N : ℕ} {g : GL (Fin N) (AfE F E)} {L : Submodule (𝓞 E) (Fin N → E)}
    (hg : Formalism.L2.Herm.Carries g L L) : Formalism.L2.Herm.Carries g⁻¹ L L := by sorry

alias «GlobalTheory».«Mem».«Col2».«TC».«ChTw».«Match».«carries_inv'» := P2M_GlobalTheory_Mem_Col2_TC_ChTw_Match_carries_inv__de2c5df1b9ff
