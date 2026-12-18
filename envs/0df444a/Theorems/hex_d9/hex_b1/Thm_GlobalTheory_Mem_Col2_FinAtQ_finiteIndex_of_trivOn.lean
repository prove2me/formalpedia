-- Prove2me | Theorems.hex_d9.hex_b1.Thm_GlobalTheory_Mem_Col2_FinAtQ_finiteIndex_of_trivOn
-- name    : GlobalTheory.Mem.Col2.FinAtQ.finiteIndex_of_trivOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:44:29.244636+00:00
-- url     : https://prove2.me/theorems/d9b17754-b4ee-50fe-b6fb-4d4e1a265835
-- title:
--   Fin At Q: finite Index of triv On
-- statement:
--   The Fin At Q construction uses the finite Index of triv On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartLocalGroupFiniteIndexAtFurtherPlace.lean#L70-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartLocalGroupFiniteIndexAtFurtherPlace.lean#L70-L92

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupLeBaseLatticeLevelStatement
import Definitions.hex_87.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupContainsPrincipalCongruenceStatement
import Definitions.hex_9a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelProductIndex_ZeroMemLatSet
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_01.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupFiniteIndexAtFurtherPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FinAtQ
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S] [Algebra S R]

theorem GlobalTheory.Mem.Col2.FinAtQ.finiteIndex_of_trivOn (L : Submodule S (n → R)) (g : ℕ) (hQ : Finite (L ⧸ mulSub L g))
    (H W : Subgroup (GL n R)) (hW : W ≤ stabGL L)
    (hH : ∀ x ∈ W, (∀ y ∈ L, ∃ z ∈ L, (x : Matrix n n R) *ᵥ y - y = g • z) → x ∈ H) :
    (H.subgroupOf W).FiniteIndex := by sorry
