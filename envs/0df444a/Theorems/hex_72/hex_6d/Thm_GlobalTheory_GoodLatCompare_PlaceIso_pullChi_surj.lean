-- Prove2me | Theorems.hex_72.hex_6d.Thm_GlobalTheory_GoodLatCompare_PlaceIso_pullChi_surj
-- name    : GlobalTheory.GoodLatCompare.PlaceIso.pullChi_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:06:52.153746+00:00
-- url     : https://prove2.me/theorems/726de9ea-d258-5cf1-9016-0442f1d05802
-- title:
--   Place Iso: pull Chi surj
-- statement:
--   The Place Iso construction uses the pull Chi surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCentralIdempotentOfGoodSeriesIdempotent.lean#L183-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCentralIdempotentOfGoodSeriesIdempotent.lean#L183-L190

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
open GlobalTheory.GoodLatCompare.PlaceIso
variable {D : D7} {Pg : Finset (Pl D.host.E)} (P : PlaceIso D Pg) {LL : Type} [Field LL]

theorem GlobalTheory.GoodLatCompare.PlaceIso.pullChi_surj (χ' : ∀ v : TypePl D, (ZMod (D.host.g v.1))ˣ →* LLˣ) : ∃ χ, P.pullChi χ = χ' := by sorry
