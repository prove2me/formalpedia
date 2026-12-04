-- Prove2me | Theorems.hex_d0.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_Br_nfAll_brTen_le
-- name    : Formalism.L2.GlobalTheoryTheory.Br.nfAll_brTen_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:10:51.455471+00:00
-- url     : https://prove2.me/theorems/d0902bb9-f30d-55b7-800a-5634cb307c9c
-- title:
--   Br: nf All br Ten le
-- statement:
--   The Br construction uses the nf All br Ten le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NfAllBrTenLe.lean#L64-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NfAllBrTenLe.lean#L64-L89

import Definitions.hex_25.hex_9e.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClasses
import Definitions.hex_da.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllBrTenLe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.nfAll_brTen_le (hT : BlockFockBound) (Tf : FormsTiedSym D u Ch chOf) (hB : Formalism.L2.Ker.BeOnTie D u)
    (P : MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ) (hP : P ∈ Formalism.L2.Forms.CSpan ((D.fm u).lam D.R.m)) :
    (Formalism.L2.Forms.nfAll (D.fm u).sg (Formalism.L2.Ker.brTen D u P) (Formalism.L2.Ker.brTen D u P)).re ≤
      (∏ τ, (D.fm u).beOn τ ^ 2) * (Formalism.L2.Forms.nfAll ((D.fm u).lam D.R.m) P P).re := by sorry
