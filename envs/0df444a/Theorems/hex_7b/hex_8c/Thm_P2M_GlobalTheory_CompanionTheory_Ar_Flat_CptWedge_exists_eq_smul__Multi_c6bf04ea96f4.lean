-- Prove2me | Theorems.hex_7b.hex_8c.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_CptWedge_exists_eq_smul__Multi_c6bf04ea96f4
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_CptWedge_exists_eq_smul__Multi_c6bf04ea96f4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:30:46.817107+00:00
-- url     : https://prove2.me/theorems/7b8cba26-3bfa-5363-87c7-2e347d70ca11
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Cpt Wedge exists eq smul  Multi c6bf04ea96f4: P2 M Global Theory Companion Theory Ar Flat Cpt Wedge exists eq smul  Multi c6bf04ea96f4
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Cpt Wedge exists eq smul  Multi c6bf04ea96f4 construction uses the P2 M Global Theory Companion Theory Ar Flat Cpt Wedge exists eq smul  Multi c6bf04ea96f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagCmTypeLatticeComparison.lean#L56-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagCmTypeLatticeComparison.lean#L56-L71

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_CptWedge_exists_eq_smul__Multi_c6bf04ea96f4 {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type}
    [AddCommGroup E] [Module Ω E] {L : Lat ξ E} {r : ℕ} {u : Fin r → E} {x : Cpt ξ} (hu : L.IsFrameAt u x)
    {a : ⋀[Ω]^r E} {α : Ω} (hα : α ≠ 0) (hw : L.wedge r x = Submodule.span (regAt ξ x) {α • a}) :
    ∃ γ : Ω, γ ≠ 0 ∧ a = γ • exteriorPower.ιMulti Ω r u := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«CptWedge».«exists_eq_smul_ιMulti» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_CptWedge_exists_eq_smul__Multi_c6bf04ea96f4
