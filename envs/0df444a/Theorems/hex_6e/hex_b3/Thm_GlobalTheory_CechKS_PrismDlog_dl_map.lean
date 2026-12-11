-- Prove2me | Theorems.hex_6e.hex_b3.Thm_GlobalTheory_CechKS_PrismDlog_dl_map
-- name    : GlobalTheory.CechKS.PrismDlog.dl_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T06:10:01.057023+00:00
-- url     : https://prove2.me/theorems/6eb38f08-6f91-5b27-82a5-1f268f974599
-- title:
--   Prism Dlog: dl map
-- statement:
--   The Prism Dlog construction uses the dl map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogChernCocycleContractionInvariantFieldTriviali.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogChernCocycleContractionInvariantFieldTriviali.lean#L31-L36

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_27.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogChernCocycleContractionInvariantFieldTriviali
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechKS GlobalTheory.CechKS.PrismDlog

theorem GlobalTheory.CechKS.PrismDlog.dl_map {R B B' : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B'] (ρ : B →ₐ[R] B')
    {a : DualNumber B} (ha : IsUnit a.fst) : dl (dualAlg ρ a) = ρ (dl a) := by sorry
