-- Prove2me | Theorems.hex_87.hex_73.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Br_weightedInner_self_eq_sum_coords_of_orthonormal__ac871cb9d9f3
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_Br_weightedInner_self_eq_sum_coords_of_orthonormal__ac871cb9d9f3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:08:10.360843+00:00
-- url     : https://prove2.me/theorems/87735c8e-d2e5-5841-bfb7-04a234301d1d
-- title:
--   P2 M Formalism L2 Global Theory Theory Br weighted Inner self eq sum coords of orthonormal  ac871cb9d9f3: P2 M Formalism L2 Global Theory Theory Br weighted Inner self eq sum coords of orthonormal  ac
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Br weighted Inner self eq sum coords of orthonormal  ac871cb9d9f3 construction uses the P2 M Formalism L2 Global Theory Theory Br weighted Inner self eq sum coords of orthonormal  ac871cb9d9f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/RestrictionSymmetric.lean#L143-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/RestrictionSymmetric.lean#L143-L172

import Definitions.hex_ca.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrExistsOfRestS
import Definitions.hex_5d.hex_f5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_RestrictionSymmetric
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix MvPolynomial NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem P2M_Formalism_L2_GlobalTheoryTheory_Br_weightedInner_self_eq_sum_coords_of_orthonormal__ac871cb9d9f3 (Tf : FormsTiedSym D u Ch chOf)
    (B : D.what₂.places.Pl → (D.fm u).clsP → Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
    (hB : ∀ w c, IsUnit (B w c).det) (o : FrP D) (ho : o.IsON) :
    ∀ w, ∀ z ∈ (D.fm u).ptC, ((D.fm u).ipP z z).re = ∑ c, ((Nat.card ((D.fm u).stabilizer₂ c) : ℝ))⁻¹ *
      (Formalism.MainNotions.product_first_zeroth_parts.nfAll (D.fm u).sg (blk (fun τ => sqAct ℂ _ (sgTr D u τ) (gPof B hB o w c τ)) (coPTS Tf B w z c))
        (blk (fun τ => sqAct ℂ _ (sgTr D u τ) (gPof B hB o w c τ)) (coPTS Tf B w z c))).re := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«Br».«weightedInner_self_eq_sum_coords_of_orthonormal'» := P2M_Formalism_L2_GlobalTheoryTheory_Br_weightedInner_self_eq_sum_coords_of_orthonormal__ac871cb9d9f3
