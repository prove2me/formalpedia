-- Prove2me | Theorems.hex_cd.hex_c7.Thm_GlobalTheory_WeylMinorDual_tensorLat_span
-- name    : GlobalTheory.WeylMinorDual.tensorLat_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:43:17.76657+00:00
-- url     : https://prove2.me/theorems/cdc7ab08-2ed9-5c14-b6d2-7ba4ee194805
-- title:
--   Weyl Minor Dual: tensor Lat span
-- statement:
--   The Weyl Minor Dual construction uses the tensor Lat span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L209-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L209-L238

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.WeylMinorDual
open Formalism.GradedWeylDivisibility
open scoped Pointwise

theorem GlobalTheory.WeylMinorDual.tensorLat_span {R K : Type} [CommRing R] [Field K] [Algebra R K] {S : Type} [Fintype S] {n : ℕ}
    {κ : S → Type} (f : ∀ s, κ s → MvPolynomial (Fin n × Fin n) K) :
    tensorLat R K (fun s => Submodule.span R (Set.range (f s))) =
      Submodule.span R (Set.range fun i : ∀ s, κ s => ten fun s => f s (i s)) := by sorry
