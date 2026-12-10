-- Prove2me | Theorems.hex_ce.hex_ae.Thm_P2M_GlobalTheory_ExpUniqCh0_jetMap_mk_X__2b51ab1385c3
-- name    : P2M_GlobalTheory_ExpUniqCh0_jetMap_mk_X__2b51ab1385c3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:03:47.44386+00:00
-- url     : https://prove2.me/theorems/ceae4fcc-2163-5dfe-b928-6ce19835b966
-- title:
--   P2 M Global Theory Exp Uniq Ch0 jet Map mk X  2b51ab1385c3: P2 M Global Theory Exp Uniq Ch0 jet Map mk X  2b51ab1385c3
-- statement:
--   The P2 M Global Theory Exp Uniq Ch0 jet Map mk X  2b51ab1385c3 construction uses the P2 M Global Theory Exp Uniq Ch0 jet Map mk X  2b51ab1385c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagonalJetSumScaleTwo.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagonalJetSumScaleTwo.lean#L18-L22

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_21.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagonalJetSumScaleTwo
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpUniqCh0

theorem P2M_GlobalTheory_ExpUniqCh0_jetMap_mk_X__2b51ab1385c3 {S : Type} [CommRing S] {α β : Type} {m : ℕ} (φ : α → MvPolynomial β S)
    (hφ : ∀ i, φ i ∈ orig S β) (r : α) :
    jetMap (m := m) φ hφ (Ideal.Quotient.mk _ (MvPolynomial.X r)) = Ideal.Quotient.mk _ (φ r) := by sorry

alias «GlobalTheory».«ExpUniqCh0».«jetMap_mk_X'» := P2M_GlobalTheory_ExpUniqCh0_jetMap_mk_X__2b51ab1385c3
