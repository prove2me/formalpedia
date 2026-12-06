-- Prove2me | Theorems.hex_b5.hex_21.Thm_P2M_GlobalTheory_WittCompl_cT_zero__96a45bfcb9fe
-- name    : P2M_GlobalTheory_WittCompl_cT_zero__96a45bfcb9fe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:44:07.183206+00:00
-- url     : https://prove2.me/theorems/b521b8bc-c3fb-5827-a392-52b41195dde8
-- title:
--   P2 M Global Theory Witt Compl c T zero  96a45bfcb9fe: P2 M Global Theory Witt Compl c T zero  96a45bfcb9fe
-- statement:
--   The P2 M Global Theory Witt Compl c T zero  96a45bfcb9fe construction uses the P2 M Global Theory Witt Compl c T zero  96a45bfcb9fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameOrthogonalComplementBasis.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameOrthogonalComplementBasis.lean#L24-L25

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_bd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameOrthogonalComplementBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.WittCompl
variable {E : Type} [Field E]

theorem P2M_GlobalTheory_WittCompl_cT_zero__96a45bfcb9fe (s : E →+* E) {p q : Type} : cT s (0 : Matrix p q E) = 0 := by sorry

alias «GlobalTheory».«WittCompl».«cT_zero'» := P2M_GlobalTheory_WittCompl_cT_zero__96a45bfcb9fe
