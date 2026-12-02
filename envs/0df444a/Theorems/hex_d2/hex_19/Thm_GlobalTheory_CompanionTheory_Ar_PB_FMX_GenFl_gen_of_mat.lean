-- Prove2me | Theorems.hex_d2.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenFl_gen_of_mat
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl.gen_of_mat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:50:33.30214+00:00
-- url     : https://prove2.me/theorems/d2198dbe-ed36-54ba-822a-1f8cd765eeb0
-- title:
--   Gen Fl: gen of mat
-- statement:
--   The Gen Fl construction uses the gen of mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameDivisorFormula.lean#L86-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameDivisorFormula.lean#L86-L109

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_a3.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelLeftStatement
import Definitions.hex_db.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorEquivOfBasisExtensionStatement
import Definitions.hex_ea.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBundleUnderEquivStatement
import Definitions.hex_7e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GMatIsGenericFlag
import Definitions.hex_d1.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LatticePullSplitInjectionStatement
import Definitions.hex_f6.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptLatticeBaseChangeStatement
import Definitions.hex_d3.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_InChartIffOfDominatesStatement
import Definitions.hex_4f.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoordinateTieTransferStatement
import Definitions.hex_1e.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptMorphismCompatStatement
import Definitions.hex_aa.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptDescentGenericPointStatement
import Definitions.hex_2d.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsGenFamRevInvSubfamilyStatement
import Definitions.hex_f9.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGenericTriangularFactorizationStatement
import Definitions.hex_09.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsGenFamAlgebraicIndependentFinrankStatement
import Definitions.hex_18.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameDivisorFormula
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl.gen_of_mat (F₀ Ω G : Type) [Field F₀] [Field Ω] [Field G] [Algebra F₀ Ω] [Algebra Ω G] [Algebra F₀ G]
    [IsScalarTower F₀ Ω G] (E₀ E' : Type) [AddCommGroup E₀] [Module F₀ E₀] [AddCommGroup E'] [Module G E']
    (j₀ : E₀ →+ E') (S : Type) [Finite S] (r : S → ℕ) (V₀ : S → Submodule F₀ E₀) (c : ∀ s, Fin (r s) → E₀)
    (b : ∀ s, Fin (r s) → E') (U : ∀ s, Matrix (Fin (r s)) (Fin (r s)) G)
    (A : ∀ s, Matrix (Fin (r s)) (Fin (r s)) Ω) (d : ℕ)
    (hc : ∀ s, LinearIndependent F₀ (c s) ∧ Submodule.span F₀ (Set.range (c s)) = V₀ s)
    (hsemi : ∀ (a : F₀) e, j₀ (a • e) = algebraMap F₀ G a • j₀ e)
    (hlin : ∀ s, LinearIndependent G fun k => j₀ (c s k)) (hU : IsGenFam Ω G U) (hA : ∀ s, IsUnit (A s).det)
    (hb : ∀ s k, b s k = ∑ l, ((A s).map (algebraMap Ω G) * U s) l k • j₀ (c s l)) (hd : 0 < d)
    (hfin : Module.finrank F₀ Ω = d) : GlobalTheory.CompanionTheory.Ar.IsGenericFlag (Ω' := G) j₀ V₀ b d := by sorry
