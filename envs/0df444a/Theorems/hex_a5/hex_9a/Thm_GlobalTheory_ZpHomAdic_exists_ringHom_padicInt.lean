-- Prove2me | Theorems.hex_a5.hex_9a.Thm_GlobalTheory_ZpHomAdic_exists_ringHom_padicInt
-- name    : GlobalTheory.ZpHomAdic.exists_ringHom_padicInt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:14:15.734811+00:00
-- url     : https://prove2.me/theorems/a59a5562-da67-4f26-8383-a08252aef9b3
-- title:
--   Zp Hom Adic: exists ring Hom padic Int
-- statement:
--   The Zp Hom Adic construction uses the exists ring Hom padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPadicIntRingHomCongrToZModPow.lean#L80-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPadicIntRingHomCongrToZModPow.lean#L80-L123

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_53.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicIntRingHomCongrToZModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
open GlobalTheory GlobalTheory.ZpHomAdic
open IsLocalRing

theorem GlobalTheory.ZpHomAdic.exists_ringHom_padicInt {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [TopologicalSpace O] (hT : IsTopologicalRing O)
    (_hC : CompactSpace O) (_hH : T2Space O) (hA : IsAdic (maximalIdeal O))
    (hp : (p : O) ∈ maximalIdeal O) :
    ∃ ι : ℤ_[p] →+* O, ∀ (x : ℤ_[p]) (k : ℕ),
      ι x - ((PadicInt.toZModPow k x).val : O) ∈ Ideal.span {(p : O) ^ k} := by sorry
