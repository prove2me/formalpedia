-- Prove2me | Theorems.hex_b3.hex_12.Thm_GlobalTheory_FlatMass_hessFlat_of_norms
-- name    : GlobalTheory.FlatMass.hessFlat_of_norms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:38:42.260479+00:00
-- url     : https://prove2.me/theorems/b312d49d-6928-56c2-a181-c11dc7ef0d82
-- title:
--   Flat Mass: hess Flat of norms
-- statement:
--   The Flat Mass construction uses the hess Flat of norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernIntegralIndependentOfCoefficient.lean#L122-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernIntegralIndependentOfCoefficient.lean#L122-L197

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DownwardChartLocalHolomorphicSection
import Definitions.hex_16.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralIndependentOfCoefficient
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg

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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.ChartGlue GlobalTheory.Points
open Topology Filter
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatMass
open GlobalTheory.CoverNorm
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.FlatMass.hessFlat_of_norms (V : Cover Y) (M : HermLB V.p)
    {lg : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ}
    (hN : Norms V M (fun _ => 1) (fun _ _ => 0) lg) (σ : 𝓞 F →+* ℂ) (D : ℕ) : HessFlat (M.φ σ) D := by sorry
