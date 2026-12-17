-- Prove2me | Theorems.hex_8b.hex_80.Thm_GlobalTheory_ChartPull_exists_chart_of_pull
-- name    : GlobalTheory.ChartPull.exists_chart_of_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:36:06.676632+00:00
-- url     : https://prove2.me/theorems/8b809e59-ade6-5c19-8aaf-1dcb5b7df638
-- title:
--   Chart Pull: exists chart of pull
-- statement:
--   The Chart Pull construction uses the exists chart of pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsChartOfTwistedMap.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsChartOfTwistedMap.lean#L39-L51

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_5a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainNbhdNormalStatement
import Definitions.hex_e9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsPullPreserveBasicOpensStatement
import Definitions.hex_22.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedMapSendsChartOpensStatement
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfTwistedMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.ChartPull

theorem GlobalTheory.ChartPull.exists_chart_of_pull : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l' : Level H)
    (Xo : Moduli D l) (Xo' : Moduli D l') (c : Coeff l) (c' : Coeff l') (Z : GMod Xo c) (Z' : GMod Xo' c')
    (σ : 𝓞 E ≃+* 𝓞 E) (π : Z'.X ⟶ Z.X) (mu : TwMap σ Z'.t Z.t π), σ H.w0 = H.w0 →
    ∀ (M : GlobalTheory.Reg.MChart Z) (x : Z'.X), π x ∈ M.U → ∃ M' : GlobalTheory.Reg.MChart Z', x ∈ M'.U := by sorry
