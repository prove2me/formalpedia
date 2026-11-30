-- Prove2me | Theorems.hex_7a.hex_e1.Thm_GlobalTheory_CxUnfold_OrbitSumGen_ptsToOrbit_injective
-- name    : GlobalTheory.CxUnfold.OrbitSumGen.ptsToOrbit_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:00:56.727416+00:00
-- url     : https://prove2.me/theorems/7ae1050f-92f0-53bc-ad73-ace8dfa1eca1
-- title:
--   Orbit Sum Gen: pts To Orbit injective
-- statement:
--   The Orbit Sum Gen construction uses the pts To Orbit injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalSumAtPlaceDecomposition.lean#L113-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalSumAtPlaceDecomposition.lean#L113-L118

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
import Definitions.hex_f4.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairWeightInvariantFormGroupConj
import Definitions.hex_28.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalSumAtPlaceDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CxUnfold GlobalTheory.CxUnfold.OrbitSumGen
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F) (β : G.Cˣ) (x : (AfP p ⊗[ℚ] G.C)ˣ)
  (t : (AfP p)ˣ) (hx : Triv G (AfP p) β x t) (Kf : Subgroup G.GAf) (K' : Subgroup (Gr G 1))
variable {G v β}
variable (G v β)

theorem GlobalTheory.CxUnfold.OrbitSumGen.ptsToOrbit_injective : Function.Injective (ptsToOrbit G v β x t hx Kf K') := by sorry
