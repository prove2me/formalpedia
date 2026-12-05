-- Prove2me | Theorems.hex_a6.hex_de.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Br_nfAll_brTen_le__eda518779d63
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_Br_nfAll_brTen_le__eda518779d63
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:05:56.135533+00:00
-- url     : https://prove2.me/theorems/a6defe70-48b0-581d-89ce-88b483bd52f7
-- title:
--   P2 M Formalism L2 Global Theory Theory Br nf All br Ten le  eda518779d63: P2 M Formalism L2 Global Theory Theory Br nf All br Ten le  eda518779d63
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Br nf All br Ten le  eda518779d63 construction uses the P2 M Formalism L2 Global Theory Theory Br nf All br Ten le  eda518779d63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlkFockLe.lean#L202-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlkFockLe.lean#L202-L207

import Definitions.hex_da.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllBrTenLe
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe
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
open MvPolynomial Matrix
open scoped ComplexOrder

theorem P2M_Formalism_L2_GlobalTheoryTheory_Br_nfAll_brTen_le__eda518779d63 {D : Formalism.BasicNotions.D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
    (Tf : Formalism.L2.Forms.FormsTiedSym D u Ch chOf) (hB : Formalism.L2.Ker.BeOnTie D u)
    (P : MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ) (hP : P ∈ Formalism.L2.Forms.CSpan ((D.fm u).lam D.R.m)) :
    (Formalism.L2.Forms.nfAll (D.fm u).sg (Formalism.L2.Ker.brTen D u P) (Formalism.L2.Ker.brTen D u P)).re ≤
      (∏ τ, (D.fm u).beOn τ ^ 2) * (Formalism.L2.Forms.nfAll ((D.fm u).lam D.R.m) P P).re := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«Br».«nfAll_brTen_le'» := P2M_Formalism_L2_GlobalTheoryTheory_Br_nfAll_brTen_le__eda518779d63
