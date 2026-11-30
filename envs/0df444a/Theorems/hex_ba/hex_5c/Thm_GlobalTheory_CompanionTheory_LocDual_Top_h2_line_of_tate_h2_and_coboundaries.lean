-- Prove2me | Theorems.hex_ba.hex_5c.Thm_GlobalTheory_CompanionTheory_LocDual_Top_h2_line_of_tate_h2_and_coboundaries
-- name    : GlobalTheory.CompanionTheory.LocDual.Top.h2_line_of_tate_h2_and_coboundaries
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:03:06.271277+00:00
-- url     : https://prove2.me/theorems/ba5c38cb-73f9-509c-8c1d-3a28f48b4bd0
-- title:
--   Top: h2 line of tate h2 and coboundaries
-- statement:
--   The Top construction uses the h2 line of tate h2 and coboundaries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/H2LineOfTateH2AndCoboundaries.lean#L207-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/H2LineOfTateH2AndCoboundaries.lean#L207-L226

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_H2LineOfTateH2AndCoboundaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Top

theorem GlobalTheory.CompanionTheory.LocDual.Top.h2_line_of_tate_h2_and_coboundaries : ∀ (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l),
    LocalTateTopDegree ((D.loc l).PD K) → CobLO ((D.loc l).PD K) → TopLine ((D.loc l).PD K) := by sorry
