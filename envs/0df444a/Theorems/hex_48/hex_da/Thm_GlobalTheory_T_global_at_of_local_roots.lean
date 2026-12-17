-- Prove2me | Theorems.hex_48.hex_da.Thm_GlobalTheory_T_global_at_of_local_roots
-- name    : GlobalTheory.T.global_at_of_local_roots
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:42:30.400933+00:00
-- url     : https://prove2.me/theorems/48da3fd0-e9c6-5482-9a74-8da8e4630b79
-- title:
--   T: global at of local roots
-- statement:
--   The T construction uses the global at of local roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalAtOfLocalRootsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalAtOfLocalRootsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalAtOfLocalRoots
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalAtOfLocalRootsStatement
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.global_at_of_local_roots : ∀ (D : D7) (Y : ShimX D.what₂.Tau) (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (w : ι → ℝ) (jc : ι → (KW p →+* ℂ)) (M : ∀ la, DV.Mdl D p Y.N (rkOf (PsiOf D (jc la)) Y.N Y.j)) (rt : ∀ la, Bool × Rt D.what₂.Tau Y.N → (M la).Z.LB), UnramE D p → Term Y p w jc M rt → (∀ la, Roots (jc la) (M la) (rt la) ∧ Comm (M la) ∧ Cons (M la) (rt la) Y.chern ∧ Local (M la)) → GlobAt Y p := by sorry
