-- Prove2me | Theorems.hex_c5.hex_be.Thm_GlobalTheory_FrameModel_isLatticeBasis_map
-- name    : GlobalTheory.FrameModel.isLatticeBasis_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:29:52.854132+00:00
-- url     : https://prove2.me/theorems/c5be1271-2307-5536-9cfd-f792b98de743
-- title:
--   Frame Model: is Lattice Basis map
-- statement:
--   The Frame Model construction uses the is Lattice Basis map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrAlphaDeterminantOrder.lean#L282-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrAlphaDeterminantOrder.lean#L282-L299

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_33.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisQuotientLatticeEigenStatement
import Definitions.hex_d2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantPropertyStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInterStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonicalStatement
import Definitions.hex_4e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrankStatement
import Definitions.hex_d4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationHerbrandEigenspaceStatement
import Definitions.hex_5c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiEigenSublatticeFreeEqDifferentScaledStatement
import Definitions.hex_48.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationOfLsmulShiftStatement
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanOfIsLatticeBasis
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationOfComponentsMemEigenSpanStatement
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.FrameModel Matrix TensorProduct
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]

theorem GlobalTheory.FrameModel.isLatticeBasis_map (hv : v.Integers O) {h N n : ℕ} (π : (Fin h → C) →ₗ[C] (Fin N → C))
    (E : Submodule C (Fin h → C)) (hE : ∀ x ∈ E, π x = 0 → x = 0) (y : Fin n → Fin h → C)
    (hy : ∀ i, y i ∈ E) (hli : LinearIndependent C y)
    (L : Submodule v.valuationSubring (Fin N → C))
    (hL : ∀ w, w ∈ L ↔ ∃ x ∈ Submodule.span O (Set.range y), π x = w) :
    GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.IsLatticeBasis v (fun i => π (y i)) L := by sorry
