-- Prove2me | Theorems.hex_50.hex_b7.Thm_UpperTheory_V_Pa_oneLevel
-- name    : UpperTheory.V.Pa.oneLevel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:45.841568+00:00
-- url     : https://prove2.me/theorems/50b7f86c-e335-5e39-88cf-e2adec4d0415
-- title:
--   Pa: one Level
-- statement:
--   The Pa construction uses the one Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/EpsilonEtaMatrices/OneLevel.lean#L236-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/EpsilonEtaMatrices/OneLevel.lean#L236-L483

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_f7.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_BdCard
import Definitions.hex_4a.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_PairEx
import Definitions.hex_e0.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_GaloisLiftMemFirstOrderDeformations
import Definitions.hex_71.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_UpConj
import Definitions.hex_87.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_CardCnd
import Definitions.hex_62.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_SumCount
import Definitions.hex_58.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_LcOfOpen
import Definitions.hex_3c.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_OneLevel
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.oneLevel :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (m q d : ℕ) (a : ArData G q d) (rep : Representation x.A G.Γ (k.M1 (x.Am m))) (rep' : Representation x.A G.Γ (k.EpsilonEtaTensorDual (x.Am m))) (e : L.Vl → ℕ) (f : Option (Fin q) → ℕ) (c₁ c₂ : ℕ), l ≠ 2 → a.Counts → IsAd G.frame (fun g => k.ρ1 (x.Am m) (h.p₀ g)) (fun _ => 1) (k.M1 (x.Am m)) rep → IsAd G.frame (fun g => k.ρ1 (x.Am m) (h.p₀ g)) (fun g => epsD k (x.Am m) (h.p g)) (k.EpsilonEtaTensorDual (x.Am m)) rep' → (∀ v, Finite (k.Zb (x.Am m) v) ∧ Nat.card (k.Zb (x.Am m) v) ≤ Nat.card x.K ^ e v) → (∀ j, Nat.card (Representation.invariants (rep'.comp (a.ι (.inr (.inr j))) : Representation x.A (a.D (.inr (.inr j))) _)) ≤ Nat.card x.K ^ f j) → Nat.card rep.invariants ≤ Nat.card x.K ^ c₁ → (Finite (Zl rep') → {y | y ∈ Zl rep' ∧ ∀ j : Fin q, y ∘ a.ι (.inr (.inr (some j))) ∈ Bl (rep'.comp (a.ι (.inr (.inr (some j)))) : Representation x.A (a.D (.inr (.inr (some j)))) _)}.ncard ≤ Nat.card (Bl rep') * Nat.card x.K ^ c₂) → (Sel1 h (x.Am m) k).Finite ∧ (Sel1 h (x.Am m) k).ncard * Nat.card x.K ^ (m * (n + nu n x.a k.g) * Fintype.card L.Vl + m * nu n x.a k.g * d) ≤ (Bd1 h (x.Am m) k).ncard * Nat.card x.K ^ (c₁ + c₂ + ∑ v, e v + ∑ j, f j) := by sorry
