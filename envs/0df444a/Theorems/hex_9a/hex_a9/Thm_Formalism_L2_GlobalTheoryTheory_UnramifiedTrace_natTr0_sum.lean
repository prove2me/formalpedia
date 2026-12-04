-- Prove2me | Theorems.hex_9a.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_natTr0_sum
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.natTr0_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:23:12.166083+00:00
-- url     : https://prove2.me/theorems/9aa97786-7a94-5631-bbbc-97a237063669
-- title:
--   Unramified Trace: nat Tr0 sum
-- statement:
--   The Unramified Trace construction uses the nat Tr0 sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/NatTr0Sum.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/NatTr0Sum.lean#L22-L26

import Definitions.hex_06.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_HeckeRamifiedZeroOfMatchingsAndDu
import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_NatTr0Sum
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.natTr0_sum (T : Forms0 D u) (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (κ : T.cls0.lev.U) {ι : Type*} (S : Finset ι) (F : ι → (D.mem u).C.Y 0 → ℂ) :
    natTr0 T γ κ (fun s => ∑ i ∈ S, F i s) = fun s => ∑ i ∈ S, natTr0 T γ κ (F i) s := by sorry
