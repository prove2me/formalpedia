-- Prove2me | Theorems.hex_92.hex_85.Thm_Formalism_L2_Forms_cspan_sgTr
-- name    : Formalism.L2.Forms.cspan_sgTr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:01:55.354572+00:00
-- url     : https://prove2.me/theorems/9285a3e4-a6fb-57eb-8b66-fb64d2e62c26
-- title:
--   Forms: cspan sg Tr
-- statement:
--   The Forms construction uses the cspan sg Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrProof.lean#L282-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrProof.lean#L282-L283

import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix MvPolynomial
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.Forms.cspan_sgTr : Formalism.MainNotions.product_first_zeroth_parts.CSpan (sgTr D u) = Formalism.MainNotions.product_first_zeroth_parts.CSpan (D.fm u).sg := by sorry
