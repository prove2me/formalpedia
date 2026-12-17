-- Prove2me | Theorems.hex_cf.hex_c9.Thm_GlobalTheory_T_exists_auxiliary_metric_pullback
-- name    : GlobalTheory.T.exists_auxiliary_metric_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:39:32.71376+00:00
-- url     : https://prove2.me/theorems/cfc9b450-d324-5381-907d-729aa3de6fd9
-- title:
--   T: exists auxiliary metric pullback
-- statement:
--   The T construction uses the exists auxiliary metric pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAuxiliaryMetricPullbackStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAuxiliaryMetricPullbackStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliaryMetricPullback
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_45.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliaryMetricPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_auxiliary_metric_pullback : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) [SmoothOfRelativeDimension Dw.dim (genStr Z)] (T : Tw Z) (x : OddPrimesWithRootsOfUnity Z), ∃ x₂ : OddPrimesWithRootsOfUnity Z, ∀ σ y, T.MetAt y (x.eigMet σ) (x₂.eigMet σ) := by sorry
