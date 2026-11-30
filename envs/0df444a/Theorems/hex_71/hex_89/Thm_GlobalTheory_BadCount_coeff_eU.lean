-- Prove2me | Theorems.hex_71.hex_89.Thm_GlobalTheory_BadCount_coeff_eU
-- name    : GlobalTheory.BadCount.coeff_eU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:28:28.503194+00:00
-- url     : https://prove2.me/theorems/71893ee0-122f-592d-8f5f-d14b7080195f
-- title:
--   Bad Count: coeff e U
-- statement:
--   The Bad Count construction uses the coeff e U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L77-L86

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
import Theorems.hex_8d.hex_0f.Thm_GlobalTheory_BadShare_Basic_coeff_eU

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
open Classical

theorem GlobalTheory.BadCount.coeff_eU (g N : ℕ) [NeZero g] (ψ₀ : AddChar (ZMod g) ℂ) (x : GL (Fin N) (ZMod g)) :
    (eU g N ψ₀).coeff x =
      if IsUniUp (x : Matrix (Fin N) (Fin N) (ZMod g)) then
        ((Finset.univ.filter fun u : GL (Fin N) (ZMod g) => IsUniUp (u : Matrix (Fin N) (Fin N) (ZMod g))).card : ℂ)⁻¹ *
          (ψ₀ (sdg (x : Matrix (Fin N) (Fin N) (ZMod g))))⁻¹ else 0 := by sorry
