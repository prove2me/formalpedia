-- Prove2me | Theorems.hex_5e.hex_ff.Thm_GlobalTheory_DedekindDimFormula_affine_heights
-- name    : GlobalTheory.DedekindDimFormula.affine_heights
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:18:17.576942+00:00
-- url     : https://prove2.me/theorems/5efffd9c-a426-522e-9812-a83f3fb8aba7
-- title:
--   Dedekind Dim Formula: affine heights
-- statement:
--   The Dedekind Dim Formula construction uses the affine heights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalMvPolynomialLocalization.lean#L133-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalMvPolynomialLocalization.lean#L133-L172

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightMaximalLePrimeAddDim
import Definitions.hex_04.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedComplementDimBound
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_16.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalMvPolynomialLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.DedekindDimFormula

theorem GlobalTheory.DedekindDimFormula.affine_heights (o A : Type) [CommRing o] [IsDomain o] [IsDedekindDomain o] [IsJacobsonRing o]
    [CommRing A] [IsDomain A] [Algebra o A] [Algebra.FiniteType o A] :
    ∃ h : ℕ, (∀ (M : Ideal A) [M.IsMaximal], M.height = (h : ℕ∞)) ∧
      ∀ (P M : Ideal A) [P.IsPrime] [M.IsMaximal],
        (M.height : WithBot ℕ∞) ≤ (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) := by sorry
