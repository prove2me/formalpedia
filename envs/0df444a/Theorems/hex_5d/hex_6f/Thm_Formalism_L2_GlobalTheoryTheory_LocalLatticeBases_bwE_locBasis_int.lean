-- Prove2me | Theorems.hex_5d.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_locBasis_int
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_locBasis_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:21:44.1749+00:00
-- url     : https://prove2.me/theorems/5d6f7a4c-28b4-52ff-bdf1-6e5f3429c182
-- title:
--   Local Lattice Bases: bw E loc Basis int
-- statement:
--   The Local Lattice Bases construction uses the bw E loc Basis int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L242-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L242-L247

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_locBasis_int (w : D.what₂.places.Pl) (hw : OverT D u w) (τ : D.what₂.Tau) {n : ℕ}
    {L : Set (Fin n → D.host.E)} {B : GL (Fin n) D.host.E} (hB : IsLocBasis (D.mem u).A.T L B)
    (x : Fin n → D.host.E) (s : ℕ) (hs : ¬ (D.mem u).A.T ∣ s) (hx : (s : D.host.E) • x ∈ L) (a : Fin n) :
    embT D τ ((((B⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *ᵥ x) a) ∈ bwA_Ow D w := by sorry
