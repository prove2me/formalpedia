-- Prove2me | Theorems.hex_75.hex_e3.Thm_GlobalTheory_LatticeData_exists_dataX_of_hasPrinc
-- name    : GlobalTheory.LatticeData.exists_dataX_of_hasPrinc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:31:10.824988+00:00
-- url     : https://prove2.me/theorems/75e3e788-a5a2-516f-b722-27630882d565
-- title:
--   Lattice Data: exists data X of has Princ
-- statement:
--   The Lattice Data construction uses the exists data X of has Princ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsRankOneCuspLatticeDataOfPrincipal.lean#L59-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsRankOneCuspLatticeDataOfPrincipal.lean#L59-L104

import Mathlib
import Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_DataXOfModel
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqOrEqNegOfPurelyImaginaryOfNormEq
import Definitions.hex_f0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TraceFormIntegralPerfectOfIsUnf
import Definitions.hex_da.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosNatMemFractionalIdeal
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_84.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRankOneCuspLatticeDataOfPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.LatticeData

theorem GlobalTheory.LatticeData.exists_dataX_of_hasPrinc : ∀ (D : D7) (T : Core D) (h : LawsCore T) (j : ℕ) (hj : InR D j), ∀ σ, GoodEmb T.Q.c σ → GlobalTheory.FrameNorm.HasPrinc (Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) T.Q.l.M → ∀ k : (T.U j σ).Comp, ∃ Xx : ReciprocityTheory.ChartRestriction.G.FD.DataX D.host.E D.R.r, Xx.toData = (T.U j σ).X k ∧ Xx.g = T.Q.l.M ∧ Xx.Λ = Submodule.span (𝓞 D.host.E) {v | ∃ a ∈ D.host.AA, ∃ u ∈ Xx.L', v = a • u} ∧ Xx.k0 = 2 * xiR D ∧ (Xx.NA : ℝ) ≤ |(NumberField.discr D.host.E : ℝ)| ∧ Xx.NC ≤ Ideal.absNorm D.host.ccK := by sorry
