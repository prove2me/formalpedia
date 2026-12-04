-- Prove2me | Theorems.hex_94.hex_7b.Thm_GlobalTheory_Mem_TypePrimes_nonempty_equiv_zmod
-- name    : GlobalTheory.Mem.TypePrimes.nonempty_equiv_zmod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:00:59.610481+00:00
-- url     : https://prove2.me/theorems/947b0d73-6613-52f2-8d45-95e7ab23fb5c
-- title:
--   Type Primes: nonempty equiv zmod
-- statement:
--   The Type Primes construction uses the nonempty equiv zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGLocIdGChiTied.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGLocIdGChiTied.lean#L11-L14

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
import Definitions.hex_ae.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGLocIdGChiTied
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_BaseChars_nonempty_equiv_zmod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr
  GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TypePrimes

theorem GlobalTheory.Mem.TypePrimes.nonempty_equiv_zmod (k : Type) [Ring k] {p : ℕ} (hp : p.Prime) (h : Nat.card k = p) : Nonempty (ZMod p ≃+* k) := by sorry
