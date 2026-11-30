-- Prove2me | Theorems.hex_b8.hex_54.Thm_GlobalTheory_SlopeFilt_nrm_pos
-- name    : GlobalTheory.SlopeFilt.nrm_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:00:35.091343+00:00
-- url     : https://prove2.me/theorems/b854cb80-a583-5369-a4ce-cd1719216c26
-- title:
--   Slope Filt: nrm pos
-- statement:
--   The Slope Filt construction uses the nrm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetSlopeDegreeInequality.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetSlopeDegreeInequality.lean#L18-L24

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanIntersectionSubspaceStatement
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankInfKerAddOneOfNeZeroStatement
import Definitions.hex_61.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLemmaSmallVectorStatement
import Definitions.hex_7f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLineLatticeEqLogIndexStatement
import Definitions.hex_52.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIndexSubLogNormEqStatement
import Definitions.hex_53.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeNormMulPowIdealStatement
import Definitions.hex_3c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SlopeFilt

theorem GlobalTheory.SlopeFilt.nrm_pos {K : Type} [Field K] {m : ℕ} (h : HermFam K (Fin m → K)) (σ : K →+* ℂ) {x : Fin m → K}
    (hx : x ≠ 0) : 0 < h.nrm σ x := by sorry
