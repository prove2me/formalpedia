-- Prove2me | Theorems.hex_c3.hex_cf.Thm_GlobalTheory_BadCount_term_eq
-- name    : GlobalTheory.BadCount.term_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:36.114391+00:00
-- url     : https://prove2.me/theorems/c3cfce28-3c30-521b-befc-f75c48b22189
-- title:
--   Bad Count: term eq
-- statement:
--   The Bad Count construction uses the term eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L210-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L210-L257

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount
open Polynomial
variable (D : D7)
open Classical

theorem GlobalTheory.BadCount.term_eq [Fintype (G0g D.nd)] (P : Subgroup (G0g D.nd)) (lam : P →* ℂˣ)
    (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ) (hW : IsWhit D P lam ψ)
    (k : Fin 2) (S : Finset (Tup D k)) (y : G0g D.nd) :
    (Formalism.L2.DIV.lvlIdem P lam).coeff y * (badElt D k S).coeff (y⁻¹ * 1) =
      if ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kv.1 ≠ k → y kv = 1 then
        (Nat.card P : ℂ)⁻¹ * ∑ t ∈ S, ∏ v : D.nd.PlG k, phiAt D k (ψ ⟨k, v⟩) (t v) (y ⟨k, v⟩) else 0 := by sorry
