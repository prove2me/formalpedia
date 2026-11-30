-- Prove2me | Theorems.hex_90.hex_a7.Thm_Formalism_L2_DIV_mem_blockTri
-- name    : Formalism.L2.DIV.mem_blockTri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:36:18.831165+00:00
-- url     : https://prove2.me/theorems/90a7d8ca-436a-4bbd-a0e0-33d1c95887d4
-- title:
--   DIV: mem block Tri
-- statement:
--   The DIV construction uses the mem block Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroup.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroup.lean#L38-L39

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

theorem Formalism.L2.DIV.mem_blockTri {b : Fin n → ℕ} {g : GL (Fin n) κ} :
    g ∈ blockTri b ↔ ∀ i j, b j < b i → (g : Matrix (Fin n) (Fin n) κ) i j = 0 := by sorry
