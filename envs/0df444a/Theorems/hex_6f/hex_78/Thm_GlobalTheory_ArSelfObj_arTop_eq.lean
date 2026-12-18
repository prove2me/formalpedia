-- Prove2me | Theorems.hex_6f.hex_78.Thm_GlobalTheory_ArSelfObj_arTop_eq
-- name    : GlobalTheory.ArSelfObj.arTop_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:37:25.174804+00:00
-- url     : https://prove2.me/theorems/6f785251-ae57-5bb6-adc6-1313fb7ceddb
-- title:
--   Ar Self Obj: ar Top eq
-- statement:
--   The Ar Self Obj construction uses the ar Top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticSelfIntersectionFormula.lean#L105-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticSelfIntersectionFormula.lean#L105-L167

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetricStatement
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopOfInduced
import Definitions.hex_c7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsDualBundleStatement
import Definitions.hex_01.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCoverStatement
import Definitions.hex_d5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegreeStatement
import Definitions.hex_58.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNormsStatement
import Definitions.hex_64.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementOfCoverAndModelStatement
import Definitions.hex_75.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedOfPositiveNormsStatement
import Definitions.hex_71.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariantStatement
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetricsStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedAdelicMetricIdentityStatement
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSelfIntersectionFormula
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.ArSelfObj
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ArInt ReciprocityTheory.AnForm.M
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} {I : ManIs M Y} {V : Cover Y}
  {ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)} {π : ∀ σ, CxPts V.p σ → M.X (ε σ)}

theorem GlobalTheory.ArSelfObj.arTop_eq (hA : GlobalTheory.Published.ArCalc) (hD : GlobalTheory.Published.ArDegree) (hdim : Y.dim = e) (hd : V.IsDown I ε π)
    {B : Adl (cxSt F) Y} {ι : Type} [Fintype ι] {ρ : ι → Adl (cxSt F) Y} {t : ι → ℝ} {g : ∀ σ : F →+* ℂ, Pts Y σ → ℝ}
    (hB : IsComb B ρ t g)
    (hg : ∀ σ σ' (y : Pts Y σ) (y' : Pts Y σ'), y'.1 = spMap (starRingEnd ℂ) ≫ y.1 → g σ' y' = g σ y)
    {u : M.Fun} (hs : M.Smooth u) (hu : ∀ a x, u a x = g _ (I.pt a x))
    (P : TrueGeo.Model Y) (hP : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme P.X) (L₀ : ι → HermLB P.p) (m : ℕ+)
    (h₀ : ∀ i, (ρ i).Induced P (L₀ i) m 0) (L : ι → HermLB V.p) (x c : ι → ℤ) (k : ℕ) (hk : 0 < k)
    (hx : ∀ i, c i * x i = k)
    (hL : ∀ i, Norms V (L i) (fun y => genAt (ρ i).D y ^ x i) (fun σ y => x i * lnAdl (ρ i) σ y)
      fun v w y => x i * (ρ i).lg v w y)
    (K : Calc M) (v : ι → K.V) (hK : K.NumOn ε π V.ν L v) :
    B.arTop = K.top (∑ i, (t i / (x i * ((ρ i).n : ℕ))) • v i + K.ar u) := by sorry
