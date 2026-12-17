-- Prove2me | Theorems.hex_81.hex_be.Thm_GlobalTheory_MixedGlobalChern_globAt_of_local
-- name    : GlobalTheory.MixedGlobalChern.globAt_of_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:12:51.528198+00:00
-- url     : https://prove2.me/theorems/81be9843-d01a-572f-a777-dedd9819fe13
-- title:
--   Mixed Global Chern: glob At of local
-- statement:
--   The Mixed Global Chern construction uses the glob At of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalAtOfLocalRoots.lean#L57-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalAtOfLocalRoots.lean#L57-L127

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Definitions.hex_e2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalAtOfLocalRoots
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open Finset GlobalTheory.HodgeTateGlobal
open GlobalTheory GlobalTheory.MixedGlobalChern

theorem GlobalTheory.MixedGlobalChern.globAt_of_local : ∀ (D : D7) (Y : ShimX D.what₂.Tau) (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (w : ι → ℝ)
    (jc : ι → (KW p →+* ℂ)) (M : ∀ la, DV.Mdl D p Y.N (rkOf (PsiOf D (jc la)) Y.N Y.j))
    (rt : ∀ la, Bool × Rt D.what₂.Tau Y.N → (M la).Z.LB), UnramE D p → Term Y p w jc M rt →
    (∀ la, Roots (jc la) (M la) (rt la) ∧ Comm (M la) ∧ Cons (M la) (rt la) Y.chern ∧ Local (M la)) → GlobAt Y p := by sorry
