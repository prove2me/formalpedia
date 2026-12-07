-- Prove2me | Theorems.hex_91.hex_7e.Thm_GlobalTheory_TrueGeo_FinLow_exists_w_le
-- name    : GlobalTheory.TrueGeo.FinLow.exists_w_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:49:27.497692+00:00
-- url     : https://prove2.me/theorems/917e8e7c-4b87-5ada-849f-82c0f433f82a
-- title:
--   Fin Low: exists w le
-- statement:
--   The Fin Low construction uses the exists w le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedSectionsFiniteMetricBound.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedSectionsFiniteMetricBound.lean#L28-L42

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Definitions.hex_d2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBound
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.FinLow
open SmallSec
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.FinLow.exists_w_le {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) {ι : Type} [Fintype ι] (c b : ι → e.O)
    (h0 : ((∑ j, c j * b j : e.O) : AlgebraicClosure F) ≠ 0) :
    ∃ j, e.w (∑ j, c j * b j : e.O) ≤ e.w (b j) := by sorry
