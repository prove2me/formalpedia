-- Prove2me | Theorems.hex_54.hex_94.Thm_P2M_GlobalTheory_TraitGeneric_range_j_subset_abLocus__1e85197fc15e
-- name    : P2M_GlobalTheory_TraitGeneric_range_j_subset_abLocus__1e85197fc15e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:53:02.718568+00:00
-- url     : https://prove2.me/theorems/54948102-689f-58c6-8069-23588e05fe70
-- title:
--   P2 M Global Theory Trait Generic range j subset ab Locus  1e85197fc15e: P2 M Global Theory Trait Generic range j subset ab Locus  1e85197fc15e
-- statement:
--   The P2 M Global Theory Trait Generic range j subset ab Locus  1e85197fc15e construction uses the P2 M Global Theory Trait Generic range j subset ab Locus  1e85197fc15e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DimZeroStalkTrivialPeriod.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DimZeroStalkTrivialPeriod.lean#L22-L28

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_27.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimZeroStalkTrivialPeriod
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TraitGeneric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem P2M_GlobalTheory_TraitGeneric_range_j_subset_abLocus__1e85197fc15e {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β) :
    Set.range Y.j ⊆ abLocus Y.t.G := by sorry

alias «GlobalTheory».«TraitGeneric».«range_j_subset_abLocus'» := P2M_GlobalTheory_TraitGeneric_range_j_subset_abLocus__1e85197fc15e
