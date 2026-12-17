-- Prove2me | Theorems.hex_5d.hex_4e.Thm_P2M_FubiniStudyChowHeightFormula__Fs_eval_Hom_eq_d5c636f5f999
-- name    : P2M_FubiniStudyChowHeightFormula__Fs_eval_Hom_eq_d5c636f5f999
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:52:05.711065+00:00
-- url     : https://prove2.me/theorems/5d4e4166-e8b7-58f4-ad1f-fe8517d58b14
-- title:
--   P2 M Fubini Study Chow Height Formula  Fs eval Hom eq d5c636f5f999: P2 M Fubini Study Chow Height Formula  Fs eval Hom eq d5c636f5f999
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Fs eval Hom eq d5c636f5f999 construction uses the P2 M Fubini Study Chow Height Formula  Fs eval Hom eq d5c636f5f999 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/FubiniStudyChowHeight/FubiniStudyChowHeightOfArExists.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/FubiniStudyChowHeight/FubiniStudyChowHeightOfArExists.lean#L24-L25

import Mathlib
import Definitions.hex_86.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6f.hex_25.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ChowFormHeightOfArch
import Definitions.hex_e6.hex_41.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralOfLintegral
import Definitions.hex_8c.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerSectionStatementHolds
import Definitions.hex_f7.hex_d8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_FubiniStudyChowHeight_FubiniStudyChowHeightOfArExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ProjSpace ChowFormHeightComparison₂.CF
attribute [local instance] MvPolynomial.gradedAlgebra
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Fs
variable (R : Type) [CommRing R] (N : ℕ)

theorem P2M_FubiniStudyChowHeightFormula__Fs_eval_Hom_eq_d5c636f5f999 (U : (PSpace R N).Opens) (t : Fin (N + 1) → Γ(PSpace R N, U)) (g : MvPolynomial (Fin (N + 1)) R) :
    eval₂Hom (algX (PSpace.str R N) U) t g = aeval t g := by sorry

alias «FubiniStudyChowHeightFormula₂».«Fs».«eval₂Hom_eq» := P2M_FubiniStudyChowHeightFormula__Fs_eval_Hom_eq_d5c636f5f999
