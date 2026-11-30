-- Prove2me | Theorems.hex_b9.hex_4a.Thm_UpperTheory_Reformulated_B_DivisibilityWeightConstant_exists_int_smul_mem
-- name    : UpperTheory.Reformulated.B.DivisibilityWeightConstant.exists_int_smul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:28:12.822473+00:00
-- url     : https://prove2.me/theorems/b94a806d-d896-5836-a0d0-d3d30a4c4c26
-- title:
--   Divisibility Weight Constant: exists int smul mem
-- statement:
--   The Divisibility Weight Constant construction uses the exists int smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Pc.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Pc.lean#L8-L22

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.DivisibilityWeightConstant.exists_int_smul_mem :
    ∀ {D : Formalism.BasicNotions.D7} {u : D.what₂.Word} (i : ℕ) (x : Formalism.MainNotions.product_first_zeroth_parts.Vl D u i),
    ∃ (r : NumberField.RingOfIntegers D.what₂.LL),
      r ≠ (0 : NumberField.RingOfIntegers D.what₂.LL) ∧
        r • x ∈
          ((D.fm u).lat
              i).L := by sorry
