-- Prove2me | Theorems.hex_62.hex_ff.Thm_P2M_GlobalTheory_ExpUniqCh0_jetMap_mk__a3db076b5f40
-- name    : P2M_GlobalTheory_ExpUniqCh0_jetMap_mk__a3db076b5f40
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:09:53.568658+00:00
-- url     : https://prove2.me/theorems/62ffc140-2de5-5061-96dc-f91beeb983ea
-- title:
--   P2 M Global Theory Exp Uniq Ch0 jet Map mk  a3db076b5f40: P2 M Global Theory Exp Uniq Ch0 jet Map mk  a3db076b5f40
-- statement:
--   The P2 M Global Theory Exp Uniq Ch0 jet Map mk  a3db076b5f40 construction uses the P2 M Global Theory Exp Uniq Ch0 jet Map mk  a3db076b5f40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagonalJetSumScaleTwo.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagonalJetSumScaleTwo.lean#L24-L28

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

theorem P2M_GlobalTheory_ExpUniqCh0_jetMap_mk__a3db076b5f40 {S : Type} [CommRing S] {α β : Type} {m : ℕ} (φ : α → MvPolynomial β S)
    (hφ : ∀ i, φ i ∈ orig S β) (P : MvPolynomial α S) :
    jetMap (m := m) φ hφ (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (MvPolynomial.aeval φ P) := by sorry

alias «GlobalTheory».«ExpUniqCh0».«jetMap_mk'» := P2M_GlobalTheory_ExpUniqCh0_jetMap_mk__a3db076b5f40
