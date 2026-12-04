-- Prove2me | Theorems.hex_90.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_nat_smul_inv
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.nat_smul_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:41:47.167757+00:00
-- url     : https://prove2.me/theorems/9071684e-9a89-5283-86d2-2c1a24a7000b
-- title:
--   Unramified Trace: nat smul inv
-- statement:
--   The Unramified Trace construction uses the nat smul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/NatSmulInv.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/NatSmulInv.lean#L10-L15

import Definitions.hex_3f.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_TNotinSq
import Definitions.hex_a2.hex_1b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_NatSmulInv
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.nat_smul_inv {E : Type} [Field E] [NumberField E] {n : ℕ} (N : ℕ) (hN : (N : E) ≠ 0) (a : 𝓞 E) (w : Fin n → E) :
    ((N : ℕ) : 𝓞 E) • (a • (((N : ℕ) : E)⁻¹ • w)) = a • w := by sorry
