-- Prove2me | Theorems.hex_d0.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_CptWedge_isPullWedge_smul__Multi_8f8525491730
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_CptWedge_isPullWedge_smul__Multi_8f8525491730
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:34:49.066128+00:00
-- url     : https://prove2.me/theorems/d04f7499-dba5-468b-b50f-d8bf3332caee
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Cpt Wedge is Pull Wedge smul  Multi 8f8525491730: P2 M Global Theory Companion Theory Ar Flat Cpt Wedge is Pull Wedge smul  Multi 8f8525491730
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Cpt Wedge is Pull Wedge smul  Multi 8f8525491730 construction uses the P2 M Global Theory Companion Theory Ar Flat Cpt Wedge is Pull Wedge smul  Multi 8f8525491730 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagCmTypeLatticeComparison.lean#L27-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagCmTypeLatticeComparison.lean#L27-L52

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_de.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ImaginaryRootConj
import Definitions.hex_eb.hex_40.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_DivMemLineLat
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_48.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLatticeGenerator
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemSpanOfIotaMultiProportional
import Definitions.hex_20.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDet
import Definitions.hex_4c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagCmTypeLatticeComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptWedge
variable {Ω₀ Ω V₀ V : Type} [Field Ω₀] [Field Ω] [AddCommGroup V₀] [Module Ω₀ V₀] [AddCommGroup V] [Module Ω V]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_CptWedge_isPullWedge_smul__Multi_8f8525491730 (i : Ω₀ →+* Ω) (j : V₀ →+ V) (hj : IsExtOver i j) {n : ℕ} {u : Fin n → V₀}
    (hu : LinearIndependent Ω₀ u) {γ : Ω₀} (hγ : γ ≠ 0) :
    CptIn.IsPullWedge i j (γ • exteriorPower.ιMulti Ω₀ n u)
      (i γ • exteriorPower.ιMulti Ω n fun k => j (u k)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«CptWedge».«isPullWedge_smul_ιMulti» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_CptWedge_isPullWedge_smul__Multi_8f8525491730
