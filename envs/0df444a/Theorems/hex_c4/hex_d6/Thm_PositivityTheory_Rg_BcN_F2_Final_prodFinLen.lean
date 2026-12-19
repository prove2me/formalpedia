-- Prove2me | Theorems.hex_c4.hex_d6.Thm_PositivityTheory_Rg_BcN_F2_Final_prodFinLen
-- name    : PositivityTheory.Rg.BcN.F2.Final.prodFinLen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:30:09.289225+00:00
-- url     : https://prove2.me/theorems/c4d6e0b3-f351-5314-b6ec-96716139bb17
-- title:
--   Final: prod Fin Len
-- statement:
--   The Final construction uses the prod Fin Len property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocFinal.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocFinal.lean#L17-L17

import Definitions.hex_5b.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeAlgebraStructureStatement
import Definitions.hex_38.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfProductsStatement
import Mathlib
import Definitions.hex_e7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfEigencharacter
import Definitions.hex_b2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsolateRepresentationAtCharacterStatement
import Definitions.hex_f4.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariantStatement
import Definitions.hex_94.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSubquotientsStatement
import Definitions.hex_4a.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocFinal
import Theorems.hex_6c.hex_dc.Thm_GlobalTheory_CompanionTheory_ProdLen_prodFinLen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcN PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcN.F2.Final
open PositivityTheory.Rg.BcN.F2
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (ι : Type) [Fintype ι] [DecidableEq ι]

theorem PositivityTheory.Rg.BcN.F2.Final.prodFinLen : ProdFinLen F ι := by sorry
