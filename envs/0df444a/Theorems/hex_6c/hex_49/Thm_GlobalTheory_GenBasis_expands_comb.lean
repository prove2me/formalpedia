-- Prove2me | Theorems.hex_6c.hex_49.Thm_GlobalTheory_GenBasis_expands_comb
-- name    : GlobalTheory.GenBasis.expands_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:21:33.350437+00:00
-- url     : https://prove2.me/theorems/6c494e41-0f73-5bcf-8c15-97c581d604d7
-- title:
--   Gen Basis: expands comb
-- statement:
--   The Gen Basis construction uses the expands comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionIndependentSections.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionIndependentSections.lean#L63-L64

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_43.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ScalCompSpecMap
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_5e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSections
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.FieldBaseChange
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GenBasis
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] [GeometricallyConnected G.hom] (hR : AdmBase R I) (U : Unif I D A G) {N : ℕ} (hN : 1 ≤ N)
  {n : ℕ} (b : Fin n → SecKM U.toUnifPre N) (Φ : Fin n → Fam D.toPre (FractionRing R) N)
  (hb : ∀ i, U.Expands N (b i) (Φ i))
include hR hN hb

theorem GlobalTheory.GenBasis.expands_comb (c : Fin n → FractionRing R) : U.Expands N (∑ i, c i • b i : SecKM U.toUnifPre N) (∑ i, c i • Φ i) := by sorry
