-- Prove2me | Theorems.hex_75.hex_ed.Thm_GlobalTheory_OmCx_prod_h
-- name    : GlobalTheory.OmCx.prod_h
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:58:33.850765+00:00
-- url     : https://prove2.me/theorems/75ed56bd-9a0a-529d-8f6d-6e750e852957
-- title:
--   Om Cx: prod h
-- statement:
--   The Om Cx construction uses the prod h property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierRatioLocalNorm.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierRatioLocalNorm.lean#L57-L67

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

theorem GlobalTheory.OmCx.prod_h {D : D7} (O : Setup D) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (z : Pts (O.var c) σ)
    (G : EigMet O.s.T.Z (embOf O.κ.e σ)) {ι : Type} (s : Finset ι) (n : ι → Letter O.S.Dw → ℤ) :
    ((O.Φ.C c).met G (∑ i ∈ s, n i)).h (∏ i ∈ s, eqn (divOf (O.Φ.C c) (n i)) (under z)) z =
      ∏ i ∈ s, ((O.Φ.C c).met G (n i)).h (eqn (divOf (O.Φ.C c) (n i)) (under z)) z := by sorry
