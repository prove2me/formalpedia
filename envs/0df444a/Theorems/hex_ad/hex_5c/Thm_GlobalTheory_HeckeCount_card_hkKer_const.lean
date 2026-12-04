-- Prove2me | Theorems.hex_ad.hex_5c.Thm_GlobalTheory_HeckeCount_card_hkKer_const
-- name    : GlobalTheory.HeckeCount.card_hkKer_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:54:33.185832+00:00
-- url     : https://prove2.me/theorems/ad5cfcd8-d581-5462-bf49-4b1bc06597cc
-- title:
--   Hecke Count: card hk Ker const
-- statement:
--   The Hecke Count construction uses the card hk Ker const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyTransferEquiv.lean#L218-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyTransferEquiv.lean#L218-L234

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
noncomputable section
open GlobalTheory GlobalTheory.HeckeCount
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G GlobalTheory.IndefiniteRowSideFullHecke.HeckeIsogenyKernels GlobalTheory.HeckeCompare

theorem GlobalTheory.HeckeCount.card_hkKer_const : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (P : Ideal (𝓞 E)) (q i : ℕ),
    GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection.IsHeckePrime l P q → ∃ n : ℕ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω]
      (z : FrPt Xo c Ω), Nonempty (Fin n ≃ hkKer (Xo := Xo) P q i Ω z) := by sorry
