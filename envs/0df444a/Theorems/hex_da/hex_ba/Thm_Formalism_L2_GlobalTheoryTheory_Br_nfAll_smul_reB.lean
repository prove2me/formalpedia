-- Prove2me | Theorems.hex_da.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_Br_nfAll_smul_reB
-- name    : Formalism.L2.GlobalTheoryTheory.Br.nfAll_smul_reB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:29:06.461111+00:00
-- url     : https://prove2.me/theorems/dabaf927-becf-5d43-bd71-bf73fd770f87
-- title:
--   Br: nf All smul re B
-- statement:
--   The Br construction uses the nf All smul re B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NfAllSmulReB.lean#L233-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NfAllSmulReB.lean#L233-L235

import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_56.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.nfAll_smul_reB {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (a : ℂ) (p : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    (Formalism.L2.Forms.nfAll lam (a • p) (a • p)).re = ‖a‖ ^ 2 * (Formalism.MainNotions.product_first_zeroth_parts.nfAll lam p p).re := by sorry
