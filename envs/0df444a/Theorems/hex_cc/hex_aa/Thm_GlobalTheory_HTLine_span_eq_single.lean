-- Prove2me | Theorems.hex_cc.hex_aa.Thm_GlobalTheory_HTLine_span_eq_single
-- name    : GlobalTheory.HTLine.span_eq_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:00:47.605401+00:00
-- url     : https://prove2.me/theorems/ccaa8bec-00fe-539f-8258-463b8d806a1e
-- title:
--   HTLine: span eq single
-- statement:
--   The HTLine construction uses the span eq single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModelWithRatio.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModelWithRatio.lean#L65-L70

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CorrespondenceDiagonal
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_fb.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdealSheafAwayFromPStatement
import Definitions.hex_6a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterSectionOnMapStatement
import Definitions.hex_66.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelWithRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.HTLine.span_eq_single {R : Type} [CommRing R] {m : ℕ} (A : Fin m → R) (k : Fin m) (hk : ∀ k', A k ∣ A k') :
    Ideal.span (Set.range A) = Ideal.span (Set.range ![A k]) := by sorry
