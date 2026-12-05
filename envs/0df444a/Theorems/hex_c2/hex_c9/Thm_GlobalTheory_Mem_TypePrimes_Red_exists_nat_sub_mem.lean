-- Prove2me | Theorems.hex_c2.hex_c9.Thm_GlobalTheory_Mem_TypePrimes_Red_exists_nat_sub_mem
-- name    : GlobalTheory.Mem.TypePrimes.Red.exists_nat_sub_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:44:18.02709+00:00
-- url     : https://prove2.me/theorems/c2c93833-c4c3-5a3c-86ad-d87ef1c4c774
-- title:
--   Red: exists nat sub mem
-- statement:
--   The Red construction uses the exists nat sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnCharacterReductionEqExp.lean#L101-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnCharacterReductionEqExp.lean#L101-L109

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_ae.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGLocIdGChiTied
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_5a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterReductionEqExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TypePrimes GlobalTheory.Mem.TypePrimes.Red
variable {X : Fields} {Pr : Primes X} {m : ℕ}

theorem GlobalTheory.Mem.TypePrimes.Red.exists_nat_sub_mem {A : Type} [CommRing A] (J : Ideal A) {p : ℕ} (hp : p.Prime) (h : Nat.card (A ⧸ J) = p) (a : A) :
    ∃ n : ℕ, a - (n : A) ∈ J := by sorry
