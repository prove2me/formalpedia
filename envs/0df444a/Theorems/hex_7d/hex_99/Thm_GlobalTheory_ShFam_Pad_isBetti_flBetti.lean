-- Prove2me | Theorems.hex_7d.hex_99.Thm_GlobalTheory_ShFam_Pad_isBetti_flBetti
-- name    : GlobalTheory.ShFam.Pad.isBetti_flBetti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:34:16.068641+00:00
-- url     : https://prove2.me/theorems/7d994ef1-6566-5f34-a140-762a357e0f32
-- title:
--   Pad: is Betti fl Betti
-- statement:
--   The Pad construction uses the is Betti fl Betti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotIsBettiZero.lean#L148-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotIsBettiZero.lean#L148-L150

import Mathlib
import Definitions.hex_9c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordAtConstMulIff
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier
open GlobalTheory.TrueCx GlobalTheory.FlatLine
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) (Φ : s.Flag) (L : CmList A)
variable {s Φ L} {k : s.Comp} {τ : D.what₂.Tau} {σ : (Φ.C k).Y.Fn} {b b' : ℂˣ}

theorem GlobalTheory.ShFam.Pad.isBetti_flBetti (h : ∃ b, IsBetti s Φ L k τ (flatSec s Φ k τ) b) :
    IsBetti s Φ L k τ (flatSec s Φ k τ) (flBetti s Φ L k τ) := by sorry
