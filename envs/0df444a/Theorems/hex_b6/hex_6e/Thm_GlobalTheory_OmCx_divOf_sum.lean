-- Prove2me | Theorems.hex_b6.hex_6e.Thm_GlobalTheory_OmCx_divOf_sum
-- name    : GlobalTheory.OmCx.divOf_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:57:22.330434+00:00
-- url     : https://prove2.me/theorems/b66e1b0c-cb2b-5b60-bbf7-f08278728b4b
-- title:
--   Om Cx: div Of sum
-- statement:
--   The Om Cx construction uses the div Of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierRatioLocalNorm.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierRatioLocalNorm.lean#L35-L40

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierRatioLocalNorm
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

theorem GlobalTheory.OmCx.divOf_sum {D : D7} (O : Setup D) (c : O.s.Comp) {ι : Type} (s : Finset ι) (n : ι → Letter O.S.Dw → ℤ) :
    divOf (O.Φ.C c) (∑ i ∈ s, n i) = ∑ i ∈ s, divOf (O.Φ.C c) (n i) := by sorry
