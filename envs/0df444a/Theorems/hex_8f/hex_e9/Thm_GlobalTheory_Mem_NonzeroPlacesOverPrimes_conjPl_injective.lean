-- Prove2me | Theorems.hex_8f.hex_e9.Thm_GlobalTheory_Mem_NonzeroPlacesOverPrimes_conjPl_injective
-- name    : GlobalTheory.Mem.NonzeroPlacesOverPrimes.conjPl_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T17:10:41.241269+00:00
-- url     : https://prove2.me/theorems/8fe9be7b-9a70-564a-a851-e265d57d7b0c
-- title:
--   Nonzero Places Over Primes: conj Pl injective
-- statement:
--   The Nonzero Places Over Primes construction uses the conj Pl injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/W1idxUnionW1jwFinite.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/W1idxUnionW1jwFinite.lean#L13-L21

import Mathlib
import Definitions.hex_00.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ForcedContentSupportPrimes
import Definitions.hex_26.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdxVanishOffFinite
import Definitions.hex_24.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_W1idxUnionW1jwFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NonzeroPlacesOverPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain

theorem GlobalTheory.Mem.NonzeroPlacesOverPrimes.conjPl_injective {K : Type} [Field K] [StarRing K] :
    Function.Injective (Formalism.DivisionValues.conjPl (K := K)) := by sorry
