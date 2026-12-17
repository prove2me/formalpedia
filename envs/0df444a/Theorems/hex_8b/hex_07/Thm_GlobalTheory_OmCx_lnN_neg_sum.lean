-- Prove2me | Theorems.hex_8b.hex_07.Thm_GlobalTheory_OmCx_lnN_neg_sum
-- name    : GlobalTheory.OmCx.lnN_neg_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:18:25.834385+00:00
-- url     : https://prove2.me/theorems/8b073ec6-6a2b-5546-91ce-13fe4980dbc9
-- title:
--   Om Cx: ln N neg sum
-- statement:
--   The Om Cx construction uses the ln N neg sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierRatioLocalNorm.lean#L69-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierRatioLocalNorm.lean#L69-L121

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

theorem GlobalTheory.OmCx.lnN_neg_sum {D : D7} (O : Setup D) (h : O.Core) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (z : Pts (O.var c) σ)
    {ι : Type} [Fintype ι] (n : ι → Letter O.S.Dw → ℤ) :
    lnN (O.met.h0 c σ (-∑ i, n i)) (genAt (divOf (O.Φ.C c) (-∑ i, n i)) (under z)) z =
      Real.log ‖ratVal (genAt (divOf (O.Φ.C c) (-∑ i, n i)) (under z) /
        ∏ i, genAt (divOf (O.Φ.C c) (n i)) (under z) ^ (-1 : ℤ)) z‖ -
      ∑ i, lnN (O.met.h0 c σ (n i)) (genAt (divOf (O.Φ.C c) (n i)) (under z)) z := by sorry
