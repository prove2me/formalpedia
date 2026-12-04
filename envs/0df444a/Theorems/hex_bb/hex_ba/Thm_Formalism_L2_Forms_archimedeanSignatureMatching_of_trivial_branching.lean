-- Prove2me | Theorems.hex_bb.hex_ba.Thm_Formalism_L2_Forms_archimedeanSignatureMatching_of_trivial_branching
-- name    : Formalism.L2.Forms.archimedeanSignatureMatching_of_trivial_branching
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:08:56.091839+00:00
-- url     : https://prove2.me/theorems/bbba15db-4702-56d2-bdca-66a944b37f3b
-- title:
--   Forms: archimedean Signature Matching of trivial branching
-- statement:
--   The Forms construction uses the archimedean Signature Matching of trivial branching property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBr.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBr.lean#L51-L55

import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_99.hex_f7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrInj
import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_Interlace
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts NumberField
variable {D : D7}

theorem Formalism.L2.Forms.archimedeanSignatureMatching_of_trivial_branching {u : D.what₂.Word} (Tf : FormsTied D u) (P : Pend D u)
    (hP : ∀ τ, P.br τ = Formalism.L2.Ker.brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ)) : ArchimedeanSignatureMatching P := by sorry
