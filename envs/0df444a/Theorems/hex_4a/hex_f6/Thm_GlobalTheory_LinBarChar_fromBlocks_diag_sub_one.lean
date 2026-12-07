-- Prove2me | Theorems.hex_4a.hex_f6.Thm_GlobalTheory_LinBarChar_fromBlocks_diag_sub_one
-- name    : GlobalTheory.LinBarChar.fromBlocks_diag_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:12:44.933285+00:00
-- url     : https://prove2.me/theorems/4af664bf-b4d7-4d3b-a603-94551068f580
-- title:
--   Lin Bar Char: from Blocks diag sub one
-- statement:
--   The Lin Bar Char construction uses the from Blocks diag sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCharacterLocalGL.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCharacterLocalGL.lean#L38-L41

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergLawApplyStatement
import Definitions.hex_e3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityUnitaryGroupVStatement
import Definitions.hex_90.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorIsometrySchwartzBruhatStatement
import Definitions.hex_1d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEqStatement
import Definitions.hex_a5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhatStatement
import Definitions.hex_56.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodingerStatement
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartzStatement
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryElementActsLocalOperatorAtPlaceStatement
import Definitions.hex_aa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingIntegralStatement
import Definitions.hex_e5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedDiagonalIntegralLinearFormStatement
import Definitions.hex_55.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingEquivariantStatement
import Definitions.hex_a6.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterLocalGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LinBarChar
open Matrix

theorem GlobalTheory.LinBarChar.fromBlocks_diag_sub_one {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    Matrix.fromBlocks A 0 0 A - 1 = Matrix.fromBlocks (A - 1) 0 0 (A - 1) := by sorry
