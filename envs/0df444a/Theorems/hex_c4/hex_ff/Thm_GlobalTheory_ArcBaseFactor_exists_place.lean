-- Prove2me | Theorems.hex_c4.hex_ff.Thm_GlobalTheory_ArcBaseFactor_exists_place
-- name    : GlobalTheory.ArcBaseFactor.exists_place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:43:03.8537+00:00
-- url     : https://prove2.me/theorems/c4ffb4c5-c7ec-5dc8-bc0d-6c3106c81cb0
-- title:
--   Arc Base Factor: exists place
-- statement:
--   The Arc Base Factor construction uses the exists place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPAdicArcBase.lean#L116-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPAdicArcBase.lean#L116-L131

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_47.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPAdicArcBase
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ArcBaseFactor

theorem GlobalTheory.ArcBaseFactor.exists_place (p : ℕ) (hp : p.Prime) : ∃ W : ValuationSubring ℂ, (p : ℂ) ∈ W.nonunits := by sorry
