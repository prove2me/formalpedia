-- Prove2me | Theorems.hex_a0.hex_10.Thm_P2M_GlobalTheory_CompanionTheory_Ar_RootGram__Multi_eq_prod_smul_2d39705486c0
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_RootGram__Multi_eq_prod_smul_2d39705486c0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:14:21.206056+00:00
-- url     : https://prove2.me/theorems/a0102376-07da-580f-9d3c-af53645ee634
-- title:
--   P2 M Global Theory Companion Theory Ar Root Gram  Multi eq prod smul 2d39705486c0: P2 M Global Theory Companion Theory Ar Root Gram  Multi eq prod smul 2d39705486c0
-- statement:
--   The P2 M Global Theory Companion Theory Ar Root Gram  Multi eq prod smul 2d39705486c0 construction uses the P2 M Global Theory Companion Theory Ar Root Gram  Multi eq prod smul 2d39705486c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagWeightedDegreeSection.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagWeightedDegreeSection.lean#L24-L42

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Definitions.hex_e4.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPointStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_cb.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTrdegEqDimensionStatement
import Definitions.hex_ca.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagTrdegFormulaStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_5d.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagWeightedDegreeSection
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootGram
variable {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_RootGram__Multi_eq_prod_smul_2d39705486c0 {b₀ b : Fin r → V} {t : Fin r → Ω}
    (h : ∀ k : Fin r, b k - t k • b₀ k ∈ flagStep Ω b₀ k) :
    exteriorPower.ιMulti Ω r b = (∏ k, t k) • exteriorPower.ιMulti Ω r b₀ := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«RootGram».«ιMulti_eq_prod_smul» := P2M_GlobalTheory_CompanionTheory_Ar_RootGram__Multi_eq_prod_smul_2d39705486c0
