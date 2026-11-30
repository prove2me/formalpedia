-- Prove2me | Theorems.hex_b9.hex_f2.Thm_Formalism_L2_DIV_diag_block_det_val
-- name    : Formalism.L2.DIV.diag_block_det_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:43:09.42095+00:00
-- url     : https://prove2.me/theorems/b9f2fbc1-3ff6-53b5-83fd-0fa672ec9e7d
-- title:
--   DIV: diag block det val
-- statement:
--   The DIV construction uses the diag block det val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroup.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroup.lean#L124-L127

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_7e.hex_41.Def_Formalism_SatakeDualWeyl_DefsCS
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {κ : Type} [CommRing κ] {n : ℕ}

theorem Formalism.L2.DIV.diag_block_det_val {b : Fin n → ℕ} (c : ℕ) {g : GL (Fin n) κ} (h : g ∈ blockTri b) :
    ((dBlk b c g : κˣ) : κ) =
      ((g : Matrix (Fin n) (Fin n) κ).submatrix (Subtype.val : {a : Fin n // b a = c} → Fin n) Subtype.val).det := by sorry
