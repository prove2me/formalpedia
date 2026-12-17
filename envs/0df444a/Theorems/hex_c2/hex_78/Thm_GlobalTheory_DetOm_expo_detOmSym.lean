-- Prove2me | Theorems.hex_c2.hex_78.Thm_GlobalTheory_DetOm_expo_detOmSym
-- name    : GlobalTheory.DetOm.expo_detOmSym
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:59:39.70674+00:00
-- url     : https://prove2.me/theorems/c2787fba-b575-5f15-a001-488f5b9112bf
-- title:
--   Det Om: expo det Om Sym
-- statement:
--   The Det Om construction uses the expo det Om Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorDetOmegaSymSum.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorDetOmegaSymSum.lean#L10-L23

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_21.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorDetOmegaSymSum
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.DetOm
open Classical

theorem GlobalTheory.DetOm.expo_detOmSym {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (g : ℕ) (a : ℕ → Bool) :
    expo Dw (detOmSym E g) = ∑ k : Fin g, (-1 : ℤ) • expo Dw (Finsupp.single (a, none, Sum.inr (k : ℕ)) 1) := by sorry
