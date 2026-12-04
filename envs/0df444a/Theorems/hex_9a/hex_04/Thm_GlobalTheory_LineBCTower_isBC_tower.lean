-- Prove2me | Theorems.hex_9a.hex_04.Thm_GlobalTheory_LineBCTower_isBC_tower
-- name    : GlobalTheory.LineBCTower.isBC_tower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:34:47.968036+00:00
-- url     : https://prove2.me/theorems/9a04ec49-da89-5dd3-bb38-863bbc6368f8
-- title:
--   Line BCTower: is BC tower
-- statement:
--   The Line BCTower construction uses the is BC tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeBaseChangeLineDegree.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeBaseChangeLineDegree.lean#L52-L57

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_9f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBaseChangeLineDegree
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
noncomputable section
open GlobalTheory GlobalTheory.LineBCTower

theorem GlobalTheory.LineBCTower.isBC_tower {K K' K'' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Field K'']
    [NumberField K''] [Algebra K K'] [Algebra K' K''] [Algebra K K''] [IsScalarTower K K' K''] {m : ℕ}
    {h : HermFam K (Fin m → K)} {h' : HermFam K' (Fin m → K')} {h'' : HermFam K'' (Fin m → K'')}
    (h1 : IsBC h h') (h2 : IsBC h h'') : IsBC h' h'' := by sorry
