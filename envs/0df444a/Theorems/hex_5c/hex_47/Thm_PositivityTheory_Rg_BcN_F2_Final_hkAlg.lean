-- Prove2me | Theorems.hex_5c.hex_47.Thm_PositivityTheory_Rg_BcN_F2_Final_hkAlg
-- name    : PositivityTheory.Rg.BcN.F2.Final.hkAlg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:14:54.010064+00:00
-- url     : https://prove2.me/theorems/5c47e2f6-0a82-5a74-be2a-081576a7105b
-- title:
--   Final: hk Alg
-- statement:
--   The Final construction uses the hk Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocFinal.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocFinal.lean#L16-L16

import Definitions.hex_5b.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeAlgebraStructureStatement
import Definitions.hex_38.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfProductsStatement
import Mathlib
import Definitions.hex_e7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfEigencharacter
import Definitions.hex_b2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsolateRepresentationAtCharacterStatement
import Definitions.hex_f4.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariantStatement
import Definitions.hex_94.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSubquotientsStatement
import Definitions.hex_4a.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocFinal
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

theorem PositivityTheory.Rg.BcN.F2.Final.hkAlg : HkAlg F ι := by sorry
