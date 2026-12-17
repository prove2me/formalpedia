-- Prove2me | Theorems.hex_81.hex_35.Thm_P2M_ChowFormHeightComparison__RegularPointExistence_fin_small_gen_342b5482f07c
-- name    : P2M_ChowFormHeightComparison__RegularPointExistence_fin_small_gen_342b5482f07c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:42:53.938478+00:00
-- url     : https://prove2.me/theorems/81351425-b49f-5ce7-8876-0bace43fca77
-- title:
--   P2 M Chow Form Height Comparison  Regular Point Existence fin small gen 342b5482f07c: P2 M Chow Form Height Comparison  Regular Point Existence fin small gen 342b5482f07c
-- statement:
--   The P2 M Chow Form Height Comparison  Regular Point Existence fin small gen 342b5482f07c construction uses the P2 M Chow Form Height Comparison  Regular Point Existence fin small gen 342b5482f07c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinSmallGen.lean#L15-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinSmallGen.lean#L15-L183

import Mathlib
import Definitions.hex_71.hex_56.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_NvalLeOfMul
import Definitions.hex_08.hex_00.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ExistsPointOfValGen
import Definitions.hex_62.hex_fb.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinSmallGen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallFin
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.RegularPointExistence
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
set_option maxHeartbeats 2000000

theorem P2M_ChowFormHeightComparison__RegularPointExistence_fin_small_gen_342b5482f07c {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (Z : Comp Xo c) (G : WTZ E)
    (hFG : (latOn U Z G).FG) (hsp : Submodule.span c.F (latOn U Z G : Set (cuspOn U Z G)) = ⊤)
    (hB : GlobalTheory.DegVal.BirOn U Z G) (la : HeightOneSpectrum (𝓞 c.F)) {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation (Om Z) Γ)
    (h1 : ∀ a : 𝓞 c.F, ν (algebraMap c.F (Om Z) (a : c.F)) ≤ 1)
    (h2 : ∀ a ∈ la.asIdeal, ν (algebraMap c.F (Om Z) (a : c.F)) < 1) (τ : ℕ) (f : cuspOn U Z (τ • G))
    (hf : ∀ v ∈ (recVals Xo c).1 la, (τ : EReal) * depthOn U Z G v ≤ v (f : Rul Xo c)) :
    ∃ l ∈ latOn U Z G, ν (genVal Z (f : Rul Xo c)) ≤ ν (genVal Z (l : Rul Xo c)) ^ τ := by sorry

alias «ChowFormHeightComparison₂».«RegularPointExistence».«fin_small_gen» := P2M_ChowFormHeightComparison__RegularPointExistence_fin_small_gen_342b5482f07c
