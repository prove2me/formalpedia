-- Prove2me | Theorems.hex_a1.hex_55.Thm_GlobalTheory_OmCx_prod_isEqn
-- name    : GlobalTheory.OmCx.prod_isEqn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:59:03.116561+00:00
-- url     : https://prove2.me/theorems/a15502a9-28b7-5c9a-b762-075fc2a2f01f
-- title:
--   Om Cx: prod is Eqn
-- statement:
--   The Om Cx construction uses the prod is Eqn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierRatioLocalNorm.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierRatioLocalNorm.lean#L46-L55

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierRatioLocalNorm
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn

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
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Toroidal GlobalTheory.CxPts
open GlobalTheory GlobalTheory.OmCx

theorem GlobalTheory.OmCx.prod_isEqn {D : D7} (O : Setup D) (c : O.s.Comp) (x : (O.var c).X) {ι : Type} (s : Finset ι)
    (n : ι → Letter O.S.Dw → ℤ) :
    (divOf (O.Φ.C c) (∑ i ∈ s, n i)).IsEqn x (∏ i ∈ s, eqn (divOf (O.Φ.C c) (n i)) x) := by sorry
