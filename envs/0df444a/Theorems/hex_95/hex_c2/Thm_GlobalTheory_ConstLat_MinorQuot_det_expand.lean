-- Prove2me | Theorems.hex_95.hex_c2.Thm_GlobalTheory_ConstLat_MinorQuot_det_expand
-- name    : GlobalTheory.ConstLat.MinorQuot.det_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:00:13.276899+00:00
-- url     : https://prove2.me/theorems/95c2683e-6885-51fc-bb2c-b09d921e9dd0
-- title:
--   Minor Quot: det expand
-- statement:
--   The Minor Quot construction uses the det expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnMinorNormInequality.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnMinorNormInequality.lean#L71-L87

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.MinorQuot
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ) {n g : ℕ} (H : Matrix (Fin n) (Fin g) K)

theorem GlobalTheory.ConstLat.MinorQuot.det_expand {k : ℕ} {S : Finset (Fin g)} {i : Fin g} (e : Fin k ≃ S)
    (e' : Fin (k + 1) ≃ (insert i S : Finset (Fin g))) (h0 : (e' 0).1 = i) (hs : ∀ j, (e' j.succ).1 = (e j).1)
    (u : Fin g → K) (hu1 : u i = 1) (hu : ∀ l, l ∉ S → l ≠ i → u l = 0) (τ : Fin (k + 1) → Fin n) :
    (H.submatrix τ (fun j => (e' j).1)).det =
      ∑ r : Fin (k + 1), (-1) ^ (r : ℕ) * H.mulVec u (τ r) *
        (H.submatrix (τ ∘ r.succAbove) (fun j => (e j).1)).det := by sorry
