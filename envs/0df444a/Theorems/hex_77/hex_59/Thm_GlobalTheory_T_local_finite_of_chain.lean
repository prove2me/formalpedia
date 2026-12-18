-- Prove2me | Theorems.hex_77.hex_59.Thm_GlobalTheory_T_local_finite_of_chain
-- name    : GlobalTheory.T.local_finite_of_chain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:52:17.759072+00:00
-- url     : https://prove2.me/theorems/77591418-0f7b-54ee-a10b-e9f4b785f955
-- title:
--   T: local finite of chain
-- statement:
--   The T construction uses the local finite of chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFiniteOfChain.lean#L250-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFiniteOfChain.lean#L250-L251

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterizationStatement
import Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveCompositionStatement
import Definitions.hex_65.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScalingStatement
import Definitions.hex_50.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkChainPeriodicRelationStatement
import Definitions.hex_20.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullbackStatement
import Definitions.hex_2e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteOfChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section

theorem GlobalTheory.T.local_finite_of_chain : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) [Fact p.Prime] (hp : p.Prime) (W : ValuationSubring ℂ) (hW : (p : ℂ) ∈ W.nonunits) (z : AdmAt S κ hp hW) (jc : KW p →+* ℂ), ∀ o : ℕ, (∀ τ : Emb D p, (phiPow D (p := p) 1)^[o] τ = τ) → HasChain z jc o → LocalFin (mdlOf z jc) o := by sorry
