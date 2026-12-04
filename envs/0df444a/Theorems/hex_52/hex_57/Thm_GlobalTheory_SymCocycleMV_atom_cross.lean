-- Prove2me | Theorems.hex_52.hex_57.Thm_GlobalTheory_SymCocycleMV_atom_cross
-- name    : GlobalTheory.SymCocycleMV.atom_cross
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:28.943484+00:00
-- url     : https://prove2.me/theorems/5257c89c-df3f-5910-a1b3-fa700b495aaa
-- title:
--   Sym Cocycle MV: atom cross
-- statement:
--   The Sym Cocycle MV construction uses the atom cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L107-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L107-L121

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymCocycleMV
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M] {d : ℕ}

theorem GlobalTheory.SymCocycleMV.atom_cross (n : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → M)
    (hu : ∀ k : ℕ, Nat.Coprime k p → Function.Bijective fun m : M => k • m) (hrel : IsRel n c)
    (hsym : IsSym n c) (i' : Fin d) (j' : ℕ) (hj' : ¬ p ∣ n i' / p ^ j') (hjn' : p ^ j' ≤ n i')
    (h0 : c (Finsupp.single i' (p ^ j')) = 0) :
    ∀ i j, i ≠ i' → p ^ j ≤ n i → c (Finsupp.single i (p ^ j)) = 0 := by sorry
