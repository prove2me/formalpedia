-- Prove2me | Theorems.hex_95.hex_2b.Thm_PositivityTheory_ThK_finInert_of
-- name    : PositivityTheory.ThK.finInert_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:31:20.314803+00:00
-- url     : https://prove2.me/theorems/952b838a-581c-58e4-95fa-81f1fd874a68
-- title:
--   Th K: fin Inert of
-- statement:
--   The Th K construction uses the fin Inert of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsEigenLift.lean#L227-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsEigenLift.lean#L227-L313

import Definitions.hex_4f.hex_77.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_CompDef
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}

theorem PositivityTheory.ThK.finInert_of (hKS : CompAtTriple) (hR : CoinvEmbeds) (hA : LocRepEx) (hB1 : KCompact)
    (hB2 : Iwasawa) (hC1 : EvLine) (hC2 : EvVac) (hD : VacEigen) (hE : InertOf) : FinInert := by sorry
